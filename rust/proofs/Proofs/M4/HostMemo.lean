import Proofs.M4.HostVisited
import Proofs.M4.HostRegionRows
import Proofs.M4.HostRegionScan

/-! On a repeated visit the catalog identifies a suffix of the incoming path.
The suffix preserves each reachable name, even if the full paths differ. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)
open Regions (Incoming)

def Placed (g : graph.Graph) (store : Regions.Store) (slots : List admission.aliases.Level)
    (q : Part) (r : Usize) (p : Path) : Prop :=
  ∃ path, Coded slots r path ∧ ∀ n, Incoming g store q n → lexical g n p = lexical g n path

variable {g : graph.Graph} {d : Network} {s : admission.order.Order} {root q : Part}
    {store : Regions.Store} {slots slots' : List admission.aliases.Level}
    {r k : Usize} {p p' : Path} {v : Validation} {m : Meter}

theorem Placed.grow (h : Placed g store slots q r p) (more : ∃ zs, slots' = slots ++ zs) :
    Placed g store slots' q r p := by
  obtain ⟨a,code,ok⟩ := h
  exact ⟨a,code.grow more,ok⟩

theorem Placed.agree {V : Part → Prop} (h : Placed g store slots q r p)
    (t : Placed g store slots q r p') : Agree g V (Incoming g store) q p p' := by
  obtain ⟨a,code,ok⟩ := h
  obtain ⟨b,read,same⟩ := t
  cases code.same read
  exact .byName fun n use => (ok n use).trans (same n use).symm

theorem Placed.outside {i : graph.Instance}
    (h : Placed g store slots (.Body i) r (HostRules.outside g i p)) :
    Placed g store slots (.Body i) r p := by
  obtain ⟨a,code,ok⟩ := h
  refine ⟨a,code,fun n use => ?_⟩
  have no : rooted g i ≠ true := use.1
  simpa [HostRules.outside,no] using ok n use

theorem known_path {keep : graph.Instance → Bool} {f : Frame}
    (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (seen : Seen g keep root f) : ∀ i ∈ f.path, Declares g s.members i := by
  intro i mem
  obtain ⟨us,vs,eq⟩ := List.mem_iff_append.mp mem
  have tail : (i :: vs) <:+ f.path := ⟨us,eq.symm⟩
  exact sv.names _ ((owned table here seen _ _ tail).submitted table here)

/-- A clean failure to enter a visit must be backed by an existing key. -/
structure Lookup (g : graph.Graph) (d : Network) (root : Part) (v : Validation) (q : Part) (p : Path)
    (b : Bool) (t : catalog.Catalog) (w : Meter) : Prop where
  advances : Advances v.clock w
  visited : Memo t w
  more : b = true → w.failure = none
  answer : w.failure = none → ∃ r, Placed g v.regions v.chains.slots.val q r p ∧
    Remembers (Multiple d root q ∨ 1 < v.regions.lists.val.length) v.visited q r b t ∧
    (Multiple d root q → ∃ suffix, Coded v.chains.slots.val r suffix ∧
      Regions.Cut g (fun n => Regions.External g d n q) p suffix)

/-- The scan is charged even on a hit. Only a new key can require
retained space. Keep the actual suffix for all memoized lookups,
including a single edge that is reachable in several contexts. -/
structure ProbeCost (g : graph.Graph) (d : Network) (root : Part) (v : Validation)
    (q : Part) (p : Path) (b : Bool) (t : catalog.Catalog) (w : Meter) (n : Nat) : Prop where
  paid : Allowance.Pays v.clock w (n * p.length) 3
  hit : b = false → w.failure = none → Allowance.Pays v.clock w (n * p.length) 0
  entry : Multiple d root q ∨ 1 < v.regions.lists.val.length →
    ∃ r suffix, Coded v.chains.slots.val r suffix ∧
      Regions.Cut g (fun a => Regions.External g d a q) p suffix ∧
      (Visited v.visited q r → b = false ∧ Allowance.Pays v.clock w (n * p.length) 0) ∧
      (b = true → Visited t q r)

/-- Only the current part's sharing mark and postorder membership are
needed. Other parts can be skipped during a source declaration scan. -/
theorem priced_first_at {n : Nat} (width : Regions.Width v.regions n)
    (shared : Aligned s.shared) (multiple : Admit.Walk.Marked s.shared q ↔ Multiple d root q)
    (members : Aligned s.members)
    (reg : Regions.Storage g d root v.regions s.after.val)
    (memo : Memo v.visited v.clock) (live : v.clock.failure = none)
    (seen : q ∈ s.after.val)
    (needs : ∀ n, Regions.Free v.regions q n ↔ Regions.External g d n q)
    (known : ∀ i ∈ p, Declares g s.members i)
    (code : Coded v.chains.slots.val k p) :
    ∃ b t w, admission.validation.Validation.first v s q k =
      .ok (b,{v with visited := t,clock := w}) ∧ Lookup g d root v q p b t w ∧
      ProbeCost g d root v q p b t w n := by
  obtain ⟨o,look,hit⟩ := indexed shared (address q).1 (address q).2
  rw [admission.validation.Validation.first,key,bind_ok,uncurry_apply_pair,look,bind_ok]
  have flag : o.isSome = true ↔ Multiple d root q := by
    cases o with
    | none => exact iff_of_false (by simp) (fun multi =>
        nomatch (hit ()).mpr (multiple.mpr multi))
    | some marker => exact iff_of_true rfl (multiple.mp ((hit ()).mp (by cases marker; rfl)))
  by_cases present : Multiple d root q ∨ 1 < v.regions.lists.val.length
  · have active : o.isSome = true ∨ 1 < v.regions.lists.val.length := by rwa [flag]
    have key_result : ∃ (r : Usize) (a : Meter),
        ∃ ignored : Bool, admission.regions.Regions.independent v.regions q = .ok ignored ∧
        (if ignored then Result.ok (v.clock,0#usize) else do
            let names ← admission.regions.Regions.names v.regions q
            let (j,w) ← admission.aliases.Chains.region v.chains s names k v.clock
            Result.ok (w,j)) = .ok (a,r) ∧ Advances v.clock a ∧
        Placed g v.regions v.chains.slots.val q r p ∧
        Allowance.Pays v.clock a (n * p.length) 0 ∧
        ∃ suffix, Coded v.chains.slots.val r suffix ∧
          Regions.Cut g (fun a => Regions.External g d a q) p suffix := by
      obtain ⟨idx,ns,read,_⟩ := reg.source _ seen
      obtain ⟨names,pick,eq⟩ := read.names reg.ok
      have check : admission.regions.Regions.independent v.regions q =
          .ok (v.regions.absent.val[idx.val]?.getD false) := by
        cases hit : v.regions.absent.val[idx.val]? with
        | none =>
          simp [admission.regions.Regions.independent,read.place reg.ok,fetch,hit]
        | some b =>
          cases b <;> simp [admission.regions.Regions.independent,read.place reg.ok,fetch,hit]
      by_cases skip : v.regions.absent.val[idx.val]? = some true
      · obtain ⟨_,row,no⟩ := reg.screened _ skip
        cases read.2.same row
        have miss (n) (hit : Regions.Free v.regions q n) (i : graph.Instance) :
            declared g i n = none := no n ((read.free reg.ok).mp hit) i
        have dropped : Regions.Cut g (Regions.Free v.regions q) p [] := by
          clear code known
          induction p with
          | nil => exact .empty
          | cons i _ ih => exact .drop (fun n hit => miss n hit i) ih
        refine ⟨0#usize,v.clock,true,by simp [check,skip],rfl,.refl _,
          ⟨[],.nil,fun _ use => dropped.keeps use.2⟩,
          (Allowance.Pays.zero _).increase (Nat.zero_le _) le_rfl,[],.nil,dropped.change needs⟩
      have use : v.regions.absent.val[idx.val]?.getD false = false := by
        cases h : v.regions.absent.val[idx.val]? with
        | none => rfl
        | some b => cases b with
          | false => rfl
          | true => exact (skip h).elim
      obtain ⟨r,a,find,adv,path,held,same⟩ := Regions.region members known code names v.clock
      have count : names.val.length ≤ n := by rw [eq]; exact width.read read.2
      refine ⟨r,a,false,by simp [check,use],by simp [pick,find],adv,
        ⟨path,held,?_⟩,(Allowance.region code find).increase (Nat.mul_le_mul_right _ count) le_rfl,
        path,held,?_⟩
      · intro n use
        exact same.keeps (by rw [eq]; exact (read.free reg.ok).mp use.2)
      apply same.change
      intro n
      rw [eq]
      exact (read.free reg.ok).symm.trans (needs n)
    obtain ⟨r,a,ignored,independent,firstRegion,adv,keep,scan,tail,encoded,cut⟩ := key_result
    obtain ⟨x,y,out,pair,pushed,probeAt,law⟩ := probe memo q r
    have go (empty : o = none) : 1 < v.regions.lists.val.length := by simpa [empty] using active
    simp only [admission.regions.Regions.has_dependencies,independent,bind_ok,firstRegion,
      pair,pushed,probeAt,
      uncurry_apply_pair]
    cases out with
    | some j =>
      exact ⟨false,v.visited,a,by simp [core.option.Option.is_some]; exact go,
        ⟨adv,memo.grow adv,by simp,fun _ =>
          ⟨r,keep,.reuse present (law.mp rfl),fun _ => ⟨tail,encoded,cut⟩⟩⟩,
        scan.increase le_rfl (Nat.zero_le _),fun _ _ => scan,fun _ =>
          ⟨r,tail,encoded,cut,fun _ => ⟨rfl,scan⟩,by simp⟩⟩
    | none =>
      obtain ⟨b,w,alloc,paid,clean,size⟩ := allocated a budget.ENTRY
      have moves := adv.trans paid
      have bill : Allowance.Pays v.clock w (n * p.length) 3 := by
        simpa [budget.ENTRY] using scan.trans (Allowance.allocate alloc)
      have absent : ¬Visited v.visited q r := fun hit => Bool.false_ne_true (law.mpr hit)
      cases b with
      | false =>
        exact ⟨false,v.visited,w,by simp [core.option.Option.is_some,alloc]; exact go,
          ⟨moves,memo.grow moves,by simp,fun ok => (Bool.false_ne_true (clean.mpr ok)).elim⟩,
          bill,fun _ ok => (Bool.false_ne_true (clean.mpr ok)).elim,
          fun _ => ⟨r,tail,encoded,cut,fun h => (absent h).elim,by simp⟩⟩
      | true =>
        obtain ⟨key',v',i,b,t,pack,push,add,ok,noted⟩ :=
          note (memo.grow adv) (entry_room (size rfl)) q r
        cases Result.ok_injective (pack.symm.trans pair)
        cases Result.ok_injective (push.symm.trans pushed)
        exact ⟨b,t,w,by
          simp [core.option.Option.is_some,alloc,add]
          intro empty short
          exact (Nat.not_lt.mpr short (go empty)).elim,
           ⟨moves,ok,fun _ => clean.mp rfl,
             fun _ => ⟨r,keep,.active present noted,fun _ => ⟨tail,encoded,cut⟩⟩⟩,
           bill,fun no _ => (absent (noted.hit.mp no).2).elim,
           fun _ => ⟨r,tail,encoded,cut,fun h => (absent h).elim,
             fun _ => (noted.saved q r).mpr (.inr ⟨trivial,rfl,rfl⟩)⟩⟩
  have absent := not_or.mp present
  have off : o = none := by
    cases o with
    | none => rfl
    | some _ => exact (absent.1 (flag.mp rfl)).elim
  refine ⟨true,v.visited,v.clock,?_,⟨.refl _,memo,fun _ => live,
    fun _ => ⟨_,⟨p,code,fun _ _ => rfl⟩,.skip present ..,fun h => (absent.1 h).elim⟩⟩,
    (Allowance.Pays.zero _).increase (Nat.zero_le _) (Nat.zero_le _),by simp,fun h => (present h).elim⟩
  simp [off,admission.regions.Regions.has_dependencies,core.option.Option.is_some,UScalar.lt_equiv,absent.2]

theorem priced_first {n : Nat} (width : Regions.Width v.regions n)
    (sv : Surveyed g d root s)
    (reg : Regions.Storage g d root v.regions s.after.val)
    (memo : Memo v.visited v.clock) (live : v.clock.failure = none)
    (seen : Reached d root q)
    (needs : ∀ n, Regions.Free v.regions q n ↔ Regions.External g d n q)
    (known : ∀ i ∈ p, Declares g s.members i)
    (code : Coded v.chains.slots.val k p) :
    ∃ b t w, admission.validation.Validation.first v s q k =
      .ok (b,{v with visited := t,clock := w}) ∧ Lookup g d root v q p b t w ∧
      ProbeCost g d root v q p b t w n := by
  obtain ⟨_,shared⟩ := sv.shared
  exact priced_first_at width shared.valid (sv.multiple q) sv.members reg memo live
    ((sv.reached q).mpr seen) needs known code

theorem first (sv : Surveyed g d root s)
    (reg : Regions.Storage g d root v.regions s.after.val)
    (memo : Memo v.visited v.clock) (live : v.clock.failure = none)
    (seen : Reached d root q)
    (needs : ∀ n, Regions.Free v.regions q n ↔ Regions.External g d n q)
    (known : ∀ i ∈ p, Declares g s.members i)
    (code : Coded v.chains.slots.val k p) :
    ∃ b t w, admission.validation.Validation.first v s q k =
      .ok (b,{v with visited := t,clock := w}) ∧ Lookup g d root v q p b t w := by
  obtain ⟨b,t,w,run,ok,_⟩ :=
    priced_first (n := Usize.max) (by intro row _; simp) sv reg memo live seen needs known code
  exact ⟨b,t,w,run,ok⟩

end RustM4.HostRules
