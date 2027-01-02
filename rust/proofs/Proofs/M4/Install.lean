import Relations.M4.Installed
import Proofs.M4.Patterns
import Proofs.M4.Index
import Proofs.M4.HostMeter

namespace RustM4.Forwarding

open Aeneas.Std katlang_kernel Ownership

variable {t u : scope.Index rewrite.Source} {owner i : graph.Instance} {n : graph.Name}
variable {p : graph.Pattern} {prior : Supply} {b : graph.Capture}

/- A permit pays for the first missing name at this owner. The price
is calculated from the input table and patterns alone. An existing
binding costs nothing, including after an earlier failure. -/
open scoped Classical in
noncomputable def missingNames (known : graph.Name → Prop) : List graph.Pattern → Nat
  | [] => 0
  | p :: ps =>
    match p.kind with
    | .Bind b =>
      if known b.name then missingNames known ps
      else 1 + missingNames (fun n => known n ∨ n = b.name) ps
    | _ => missingNames known ps

def presentAt (id : graph.Instance) (r : rewrite.Rewrites) (n : graph.Name) : Prop :=
  ∃ x, Entry r.lifted id n x

def remaining (m : budget.Meter) : Nat :=
  if m.failure.isSome then 0 else m.max_storage.val - m.storage.val

/-- All fresh keys in this prefix were paid for. The lookup rule in
Extends keeps every existing source, including its original mode. -/
structure Filled (id : graph.Instance) (ps : List graph.Pattern)
    (r : rewrite.Rewrites) (m : budget.Meter) (u : rewrite.Rewrites) (z : budget.Meter) : Prop where
  extendsTable : Extends id ps r u
  entries : u.lifted.entries.val.length =
    r.lifted.entries.val.length + missingNames (presentAt id r) ps
  charged : z.storage.val = m.storage.val + missingNames (presentAt id r) ps
  available : remaining m = missingNames (presentAt id r) ps + remaining z
  ceiling : z.max_storage = m.max_storage
  first : z.failure = m.failure
  reused : missingNames (presentAt id r) ps = 0 → u = r ∧ z = m

/-- The scan continues after a refusal. Its table then stays exactly
at the prefix before the first unaffordable name. A stopped meter can
still count attempts, so only its first reason is used to identify it. -/
structure Installation (id : graph.Instance) (ps : List graph.Pattern)
    (r : rewrite.Rewrites) (m : budget.Meter) (u : rewrite.Rewrites) (z : budget.Meter) : Prop where
  aligned : Aligned u.lifted
  first : m.failure ≠ none → z.failure = m.failure
  frozen : m.failure ≠ none → u = r
  complete : missingNames (presentAt id r) ps ≤ remaining m → Filled id ps r m u z
  refused : remaining m < missingNames (presentAt id r) ps →
    ∃ front p rest b before stopped, ps = front ++ p :: rest ∧ p.kind = .Bind b ∧
      Filled id front r m u before ∧ remaining before = 0 ∧ Exact u.lifted id b.name none ∧
      budget.Meter.allocate before 1#usize = .ok (false,stopped) ∧
      z.failure = stopped.failure ∧
      z.failure = m.failure.orElse (fun _ => some (.Storage m.max_storage))

variable {id : graph.Instance} {r s v : rewrite.Rewrites} {m z w : budget.Meter}
variable {ps : List graph.Pattern}

private theorem append_one (id i : graph.Instance) (n : graph.Name) (old : Supply)
    (p : graph.Pattern) (ps : List graph.Pattern) :
    installed id i n old (p::ps) =
      installed id i n (old.or (matchesAt id i n p)) ps := by
  cases old <;> cases hit : matchesAt id i n p <;> simp [installed,hit]

private theorem empty_filled : Filled id [] r m r m := by
  refine ⟨⟨rfl,?_⟩,by simp [missingNames],by simp [missingNames],
    by simp [missingNames],rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  intro i n old read
  simpa [installed] using read

private structure Step (id : graph.Instance) (p : graph.Pattern)
    (r : rewrite.Rewrites) (m : budget.Meter) (s : rewrite.Rewrites) (z : budget.Meter)
    (k : Nat) : Prop where
  next : s = {r with lifted := s.lifted}
  lookup : ∀ i n old, Exact r.lifted i n old →
    Exact s.lifted i n (old.or (matchesAt id i n p))
  price : ∀ xs, missingNames (presentAt id r) (p :: xs) = k + missingNames (presentAt id s) xs
  entries : s.lifted.entries.val.length = r.lifted.entries.val.length + k
  paid : z.storage.val = m.storage.val + k
  available : remaining m = k + remaining z
  ceiling : z.max_storage = m.max_storage
  first : z.failure = m.failure
  free : k = 0 → s = r ∧ z = m

private theorem Step.fill {k} (h : Step id p r m s z k) (t : Filled id ps s z v w) :
    Filled id (p :: ps) r m v w := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,t.ceiling.trans h.ceiling,t.first.trans h.first,?_⟩
  · exact t.extendsTable.1.trans (congrArg (fun y : rewrite.Rewrites =>
      {y with lifted := v.lifted}) h.next)
  · intro i n old prior
    rw [append_one]
    exact t.extendsTable.2 _ _ _ (h.lookup i n old prior)
  · rw [t.entries,h.entries,h.price,Nat.add_assoc]
  · rw [t.charged,h.paid,h.price,Nat.add_assoc]
  · rw [h.price,h.available,t.available,Nat.add_assoc]
  · rw [h.price,Nat.add_eq_zero_iff]
    rintro ⟨a,b⟩
    exact ⟨(t.reused b).1.trans (h.free a).1,(t.reused b).2.trans (h.free a).2⟩

private theorem Step.then_scan {k} (h : Step id p r m s z k)
    (t : Installation id ps s z v w) : Installation id (p :: ps) r m v w := by
  refine ⟨t.aligned,fun bad => (t.first (by rwa [h.first])).trans h.first,?_,?_,?_⟩
  · intro bad
    have low : remaining m = 0 := by
      cases e : m.failure with
      | none => exact (bad e).elim
      | some stop => simp [remaining,e]
    have zero := h.available
    rw [low] at zero
    exact (t.frozen (by rwa [h.first])).trans (h.free (by omega)).1
  · rw [h.price,h.available,Nat.add_le_add_iff_left]
    exact fun ok => h.fill (t.complete ok)
  · rw [h.price,h.available,Nat.add_lt_add_iff_left]
    intro over
    obtain ⟨front,q,rest,b,before,stopped,eq,kind,ready,none,miss,no,reason,failed⟩ :=
      t.refused over
    refine ⟨p :: front,q,rest,b,before,stopped,by rw [eq,List.cons_append],
      kind,h.fill ready,none,miss,no,reason,?_⟩
    rw [failed,h.first,h.ceiling]

private theorem skip (free : ∀ i n old, Exact r.lifted i n old →
    old.or (matchesAt id i n p) = old)
    (price : ∀ xs, missingNames (presentAt id r) (p :: xs) = missingNames (presentAt id r) xs) :
    Step id p r m r m 0 :=
  ⟨rfl,fun i n old read => by rw [free i n old read]; exact read,
    fun xs => by rw [price,Nat.zero_add],rfl,rfl,by rw [Nat.zero_add],rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

private theorem debit (m : budget.Meter) :
    (remaining m = 0 ∧ ∃ z, budget.Meter.allocate m 1#usize = .ok (false,z) ∧
        z.failure = m.failure.orElse (fun _ => some (.Storage m.max_storage))) ∨
    ∃ z, budget.Meter.allocate m 1#usize = .ok (true,z) ∧ z.storage.val = m.storage.val + 1 ∧
      remaining m = 1 + remaining z ∧ z.max_storage = m.max_storage ∧ z.failure = m.failure := by
  simp only [budget.Meter.allocate,lift,bind_ok]
  split
  next over =>
    have limit : m.max_storage.val - m.storage.val < 1 := by
      simpa [UScalar.lt_equiv,RustM3.sub_val] using over
    cases h : m.failure with
    | none =>
      exact .inl ⟨by simp [remaining,h]; omega,{m with failure := some (.Storage m.max_storage)},
        by simp [budget.Meter.stop,h],rfl⟩
    | some stop =>
      exact .inl ⟨by simp [remaining,h],m,by simp [budget.Meter.stop,h],by rw [h]; rfl⟩
  next room =>
    let z := {m with storage := core.num.Usize.saturating_add m.storage 1#usize}
    cases h : m.failure with
    | some stop =>
      exact .inl ⟨by simp [remaining,h],z,by simp [z,h,core.option.Option.is_none],
        by simp [z,h]⟩
    | none =>
      have enough : 1 ≤ m.max_storage.val - m.storage.val := by
        simp [UScalar.lt_equiv,RustM3.sub_val] at room
        omega
      have total : m.max_storage.val ≤ Usize.max := by
        simp only [Usize.max,Usize.numBits]
        exact Nat.le_sub_one_of_lt m.max_storage.hBounds
      have spent : z.storage.val = m.storage.val + 1 := by
        have small : m.storage.val + (1#usize).val ≤ Usize.max := by simp; omega
        simpa [z] using RustM3.add_val m.storage 1#usize small
      refine .inr ⟨z,by simp [z,h,core.option.Option.is_none],spent,?_,rfl,h⟩
      have free : z.failure = none := h
      have limit : z.max_storage = m.max_storage := rfl
      simp [remaining,h,free,limit,spent]
      omega

private theorem insert_fresh (aligned : Aligned r.lifted) (kind : p.kind = .Bind b)
    (miss : ¬ presentAt id r b.name) (space : r.lifted.entries.val.length < Usize.max)
    (spent : z.storage.val = m.storage.val + 1) (available : remaining m = 1 + remaining z)
    (cap : z.max_storage = m.max_storage) (first : z.failure = m.failure) :
    ∃ k, scope.Index.insert r.lifted id b.name (⟨id,b.mode⟩ : rewrite.Source) = .ok (true,k) ∧
      Aligned k ∧ Step id p r m {r with lifted := k} z 1 := by
  obtain ⟨fresh,k,run,ok,new,more⟩ := insert aligned id b.name ⟨id,b.mode⟩ space
  have yes := new.mpr miss
  subst fresh
  obtain ⟨size,lookup⟩ := more
  refine ⟨k,run,ok,rfl,?_,?_,by simp [size],spent,available,cap,first,by simp⟩
  · intro i n old read v
    change _ ↔ Entry k i n v
    rw [lookup,←read]
    by_cases found : i = id ∧ n = b.name
    · obtain ⟨rfl,rfl⟩ := found
      cases old
      · simp [matchesAt,kind,eq_comm]
      exact False.elim (miss ⟨_,(read _).mp rfl⟩)
    simp [matchesAt,kind,found,←and_assoc]
  · have known : presentAt id {r with lifted := k} =
        fun n => presentAt id r n ∨ n = b.name := by
      funext n
      apply propext
      simp only [presentAt,lookup]
      constructor
      · rintro ⟨y,h | h⟩
        · exact .inl ⟨y,h⟩
        exact .inr h.2.1
      rintro (⟨y,h⟩ | eq)
      · exact ⟨y,.inl h⟩
      exact ⟨_,.inr ⟨trivial,eq,rfl⟩⟩
    intro xs
    rw [missingNames,kind,known]
    simp [miss]

/- The pattern expansion supplies the physical bound. The distinct
missing keys independently determine which prefix can be installed. -/
set_option maxHeartbeats 2400000 in
theorem install_all {g : graph.Graph} {c : walk.PatternWalk} {ps : List graph.Pattern}
    {r : rewrite.Rewrites} (ready : Patterns.Ready g c ps) (table : Aligned r.lifted)
    (room : r.lifted.entries.val.length + ps.length ≤ Usize.max) (id : graph.Instance)
    (m : budget.Meter) :
    ∃ u z, rewrite.Rewrites.install_loop g r id m c = .ok (u,z) ∧ Installation id ps r m u z := by
  induction ps generalizing c r m with
  | nil =>
    obtain ⟨_,get,_⟩ := Patterns.advance ready
    exact ⟨r,m,by rw [rewrite.Rewrites.install_loop,get]; simp,
      table,fun _ => rfl,fun _ => rfl,fun _ => empty_filled,by simp [missingNames]⟩
  | cons p ps ih =>
    obtain ⟨d,get,next⟩ := Patterns.advance ready
    have tail : Patterns.Ready g d ps := next
    simp only [List.length_cons] at room
    rw [rewrite.Rewrites.install_loop,get]
    simp
    cases kind : p.kind with
    | Bind b =>
      obtain ⟨answer,read,old⟩ := indexed table id b.name
      cases answer with
      | some x =>
        have existsKey : presentAt id r b.name := ⟨x,(old x).mp rfl⟩
        have step : Step id p r m r m 0 := by
          apply skip
          · intro i n prior same
            cases prior
            · have ne : ¬ (i = id ∧ n = b.name) := by
                rintro ⟨rfl,rfl⟩
                cases (same x).mpr ((old x).mp rfl)
              simp [matchesAt,kind,ne]
            rfl
          intro xs
          simp [missingNames,kind,existsKey]
        obtain ⟨u,z,walk,ok⟩ := ih tail table (by omega) m
        exact ⟨u,z,by simpa [read,core.option.Option.is_none] using walk,step.then_scan ok⟩
      | none =>
        have miss : ¬presentAt id r b.name := by
          rintro ⟨x,h⟩
          cases (old x).mpr h
        rcases debit m with ⟨zero,w,denied,why⟩ | ⟨w,grant,spent,available,limit,first⟩
        · have stop : w.failure ≠ none := by rw [why]; cases m.failure <;> simp
          obtain ⟨u,z,walk,ok⟩ := ih tail table (by omega) w
          have same := ok.frozen stop
          subst u
          have first := ok.first stop
          refine ⟨r,z,by simpa [read,core.option.Option.is_none,denied] using walk,
            table,?_,fun _ => rfl,?_,?_⟩
          · intro bad
            rw [first,why]
            cases h : m.failure with
            | none => exact (bad h).elim
            | some => rfl
          · simp [missingNames,kind,miss,zero]
          · exact fun _ => ⟨[],p,ps,b,m,w,rfl,kind,empty_filled,zero,old,denied,first,
              first.trans why⟩
        obtain ⟨k,put,aligned,step⟩ := insert_fresh table kind miss (by omega)
          spent available limit first
        have size : k.entries.val.length = r.lifted.entries.val.length + 1 := step.entries
        obtain ⟨u,z,walk,ok⟩ := ih (r := {r with lifted := k}) tail aligned
          (by change k.entries.val.length + ps.length ≤ _; omega) w
        exact ⟨u,z,by simpa [read,core.option.Option.is_none,grant,put] using walk,
          step.then_scan ok⟩
    | Sequence _ | List _ | Unpack _ | Number _ | Text _ | Boolean _ =>
      obtain ⟨u,z,walk,ok⟩ := ih tail table (by omega) m
      have step : Step id p r m r m 0 := by
        apply skip
        · intro i n prior _
          cases prior <;> simp [matchesAt,kind]
        intro xs
        simp [missingNames,kind]
      exact ⟨u,z,walk,step.then_scan ok⟩

theorem Installation.preserves (h : Installation id ps r m v z)
    (i : graph.Instance) (n : graph.Name) (x : rewrite.Source)
    (prior : Exact r.lifted i n (some x)) : Exact v.lifted i n (some x) := by
  by_cases ok : missingNames (presentAt id r) ps ≤ remaining m
  · exact (h.complete ok).extendsTable.2 _ _ _ prior
  obtain ⟨_,_,_,_,_,_,_,_,paid,_⟩ := h.refused (Nat.lt_of_not_ge ok)
  exact paid.extendsTable.2 _ _ _ prior

end RustM4.Forwarding
