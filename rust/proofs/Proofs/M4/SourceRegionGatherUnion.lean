import Proofs.M4.SourceRegionGatherNames
import Proofs.M4.SourceRegionCollectors

/-! Rust reads every physical edge, including the zero place of a skipped
child. The transfer to the selected network happens only after the scan.
The joined index remembers places across intervening, unrelated edges. -/

namespace RustM4.SourceAdmission.SourceRegionGather

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph HostRules
open HostRules.Regions
open Ownership (Aligned Entry)

variable {g : graph.Graph} {r : Network} {i : graph.Node} {p : Part} {xs : List Part}
    {s : admission.order.Order} {t a : Store} {links : Aliases} {m w z : Meter}
    {u v : Group} {k : Usize} {ns : List graph.Name}

/-- Facts about one visit. The list of children is in the order used by
the extracted loops. Skipped children still have a physical read at zero. -/
structure Visit (g : graph.Graph) (r : Network) (i : graph.Node) (p : Part)
    (t : Store) (xs : List Part) : Prop where
  here : OpenAt (selected g r) (.Expr i) p
  children : Children g true p (r.children p)
  bound : (r.children p).length ≤ Usize.max
  storage : Storage g (selected g r) (.Expr i) t xs
  rows : ∀ e ∈ r.children p, ∃ j ns, ReadsAt t e.part j ns ∧
    (∀ x ∈ ns, Used g (selected g r) (.Expr i) x) ∧
    (available g e.part = false → j = 0#usize ∧ ns = [])
  inputs : ∀ x, Input g (selected g r) t p x ↔ Input g r t p x
  relevant : Relevant g p

/-- A reused row, or a fresh row after a successful allocation. -/
theorem Visit.publish (h : Visit g r i p t xs) (adv : Advances m z)
    (places : a.places = t.places) (flags : a.absent = t.absent)
    (size : a.lists.val.length ≤ t.lists.val.length + 1)
    (keeps : ∀ {j ls}, Row t j ls → Row a j ls) (row : Row a k ns)
    (names : ∀ x, x ∈ ns ↔ Input g r t p x ∧ ¬Hidden g (level p) x) :
    Collected g (selected g r) (.Expr i) t p m k a z := by
  refine ⟨adv,places,flags,size,keeps,ns,row,?_,?_,?_⟩
  · intro x mem
    rcases ((names x).mp mem).1 with own|⟨e,edge,hit⟩
    · exact ⟨_,h.here.1,h.here.2,own⟩
    obtain ⟨_,_,read,used,_⟩ := h.rows e edge
    exact used x ((read.free h.storage.ok).mp hit)
  · intro _ _ x hit
    by_cases closed : Hidden g (level p) x
    · exact .inr closed
    exact .inl ((names x).mpr ⟨(h.inputs x).mp hit,closed⟩)
  intro _ x mem
  obtain ⟨input,visible⟩ := (names x).mp mem
  exact ⟨h.relevant,visible,(h.inputs x).mpr input⟩

variable {arcs es : List Arc} {pos : Usize} {e : Arc}

/-- Each step reads the next physical arc and advances without saturation. -/
theorem next_arc (cap : arcs.length ≤ Usize.max) (tail : arcs.drop pos.val = e :: es) :
    arcs[pos.val]? = some e ∧ arcs.drop (inc pos).val = es := by
  have gt : pos.val < arcs.length := by
    have := congrArg List.length tail
    simp at this
    omega
  rw [List.drop_eq_getElem_cons gt] at tail
  obtain ⟨hd,tl⟩ := List.cons.inj tail
  have get : arcs[pos.val]? = some e := by simp [gt,hd]
  exact ⟨get,by rwa [(further get cap).1]⟩

private def Covered (g : graph.Graph) (t : Store) (p : Part) (m : Meter) (u : Group)
    (seen : scope.Index Unit) : Prop :=
  m.failure = none → ∀ j ls, Entry seen j 0#usize () → Row t j ls →
    ∀ x ∈ ls, x ∈ u.names.val ∨ Hidden g (level p) x

private theorem place {seen next : scope.Index Unit} {b : Bool} {ls : Slice graph.Name}
    (aligned : Aligned s.members) (known : ∀ j, level p = some j → Declares g s.members j)
    (ok : Indexed (level p) u) (valid : Aligned seen) (before : Covered g t p m u seen)
    (row : Row t k ls.val) (put : scope.Index.insert seen k 0#usize () = .ok (b,next))
    (call : (if b then admission.regions.Union.join u s ls m else .ok (u,m)) = .ok (v,w)) :
    Indexed (level p) v ∧ Aligned next ∧ Covered g t p w v next ∧
      (w.failure = none → m.failure = none ∧
        ∀ x, x ∈ v.names.val ↔ x ∈ u.names.val ∨ x ∈ ls.val ∧ ¬Hidden g (level p) x) := by
  obtain ⟨after,first,entries,_⟩ := Lookup.posted_unit valid put
  have step : Indexed (level p) v ∧ (w.failure = none → m.failure = none ∧
      ∀ x, x ∈ v.names.val ↔ x ∈ u.names.val ∨ x ∈ ls.val ∧ ¬Hidden g (level p) x) := by
    cases b with
    | true => exact joined aligned known ok call
    | false =>
      cases Result.ok_injective call
      have prior : Entry seen k 0#usize () := by
        by_contra miss
        cases first.mpr miss
      refine ⟨ok,fun clean => ⟨clean,fun x => ⟨.inl,?_⟩⟩⟩
      rintro (old|⟨mem,visible⟩)
      · exact old
      exact (before clean _ _ prior row x mem).resolve_right visible
  refine ⟨step.1,after,?_,step.2⟩
  intro clean j names hit stored x mem
  obtain ⟨paid,added⟩ := step.2 clean
  rcases (entries j _).mp hit with old|⟨rfl,_⟩
  · exact (before paid _ _ old stored x mem).imp_left fun a => (added x).mpr (.inl a)
  by_cases hidden : Hidden g (level p) x
  · exact .inr hidden
  exact .inl ((added x).mpr (.inr ⟨by rwa [row.same stored],hidden⟩))

private theorem gather {seen : scope.Index Unit}
    (h : Visit g r i p t xs) (aligned : Aligned s.members)
    (known : ∀ j, level p = some j → Declares g s.members j)
    (tail : (r.children p).drop pos.val = es)
    (ok : Indexed (level p) u) (valid : Aligned seen) (before : Covered g t p m u seen)
    (call : admission.regions.Regions.union_loop t g s p m u seen pos = .ok (w,v))
    (clean : w.failure = none) :
    m.failure = none ∧ Folded g t p es u v := by
  induction es generalizing pos m u seen with
  | nil =>
    have last : (r.children p)[pos.val]? = none := List.getElem?_eq_none (by simpa using tail)
    rw [admission.regions.Regions.union_loop,child h.children,last,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨clean,fun _ a => a,by simp,fun _ a => .inl a⟩
  | cons e es ih =>
    obtain ⟨get,rest⟩ := next_arc h.bound tail
    obtain ⟨j,ns,read,_⟩ := h.rows e (List.mem_of_getElem? get)
    obtain ⟨ls,names,eq⟩ := read.names h.storage.ok
    subst ns
    rw [admission.regions.Regions.union_loop,child h.children,get,bind_ok] at call
    simp only [read.place h.storage.ok,bind_ok] at call
    obtain ⟨⟨b,next⟩,put,call⟩ := returned call
    obtain ⟨⟨m',u'⟩,step,call⟩ := returned call
    have run : (if b then admission.regions.Union.join u s ls m else .ok (u,m)) =
        .ok (u',m') := by
      cases b
      · cases Result.ok_injective step
        rfl
      simp only [↓reduceIte,names,bind_ok] at step
      obtain ⟨⟨_,_⟩,join,step⟩ := returned step
      cases Result.ok_injective step
      exact join
    obtain ⟨index,after,covered,added⟩ := place aligned known ok valid before read.2 put run
    simp only [uncurry_apply_pair,lift,bind_ok] at call
    obtain ⟨paid,keep,forward,back⟩ := ih rest index after covered call
    obtain ⟨start,first⟩ := added paid
    refine ⟨start,fun x mem => keep x ((first x).mpr (.inl mem)),?_,?_⟩
    · intro a mem x hit
      rcases List.mem_cons.mp mem with rfl|later
      · by_cases hidden : Hidden g (level p) x
        · exact .inr hidden
        exact .inl (keep x ((first x).mpr (.inr ⟨(read.free h.storage.ok).mp hit,hidden⟩)))
      exact forward a later x hit
    intro x mem
    rcases back x mem with early|⟨visible,a,later,hit⟩
    · rcases (first x).mp early with old|⟨listed,visible⟩
      · exact .inl old
      exact .inr ⟨visible,e,List.mem_cons_self,(read.free h.storage.ok).mpr listed⟩
    exact .inr ⟨visible,a,List.mem_cons_of_mem _ later,hit⟩

/-- Allocation only publishes a nonempty union on a clean meter. An empty
union and an allocation refusal both return the original zero row. -/
theorem union {d : Diagram} (layout : Layout g .Evaluation d) (here : p ∈ d.nodes)
    (depth : Structural.Below d p 300) (h : Visit g r i p t xs) (tracked : Tracks g links)
    (aligned : Aligned s.members) (known : ∀ j, level p = some j → Declares g s.members j)
    (call : admission.regions.Regions.union t g s links p m = .ok (k,a,z)) :
    Collected g (selected g r) (.Expr i) t p m k a z := by
  have adv := SourceMeter.collected h.children h.bound call
  obtain ⟨u,make,empty,packed⟩ := fresh g (selected g r) (.Expr i) (level p)
  unfold admission.regions.Regions.union at call
  obtain ⟨l,atLevel,call⟩ := returned call
  have eq : l = level p := by cases p <;> exact (Result.ok_injective atLevel).symm
  subst l
  rw [make,bind_ok] at call
  obtain ⟨⟨m₁,v⟩,start,call⟩ := returned call
  have initial : seed u g s links m (level p) = .ok (m₁,v) := by
    generalize level p = l at start ⊢
    cases l <;> exact start
  obtain ⟨ok,first⟩ := seeded layout here depth tracked aligned known
    ⟨packed.level,packed.ok,packed.hits⟩ empty initial
  obtain ⟨seen,init,valid,_,blank⟩ := Ownership.empty Unit
  have covered : Covered g t p m₁ v seen := by
    intro _ j _ hit
    cases (blank j 0#usize ()).mpr hit
  simp only [uncurry_apply_pair,init,bind_ok] at call
  obtain ⟨⟨w,f⟩,loop,call⟩ := returned call
  have names (clean : w.failure = none) (x) :
      x ∈ f.names.val ↔ Input g r t p x ∧ ¬Hidden g (level p) x := by
    obtain ⟨paid,keep,forward,back⟩ := gather h aligned known (es := r.children p)
      (by simp) ok valid covered loop clean
    constructor
    · intro mem
      rcases back x mem with old|⟨visible,hit⟩
      · exact ((first paid x).mp old).imp_left Or.inl
      exact ⟨.inr hit,visible⟩
    rintro ⟨own|⟨e,edge,hit⟩,visible⟩
    · exact keep x ((first paid x).mpr ⟨own,visible⟩)
    exact (forward e edge x hit).resolve_right visible
  simp only [uncurry_apply_pair] at call
  split at call
  next zero =>
    cases Result.ok_injective call
    have nil : f.names.val = [] :=
      List.length_eq_zero_iff.mp (by simpa using congrArg UScalar.val zero)
    refine Collected.zero h.storage adv ?_
    intro clean _ x hit
    by_contra visible
    have mem := (names clean x).mpr ⟨(h.inputs x).mp hit,visible⟩
    simp [nil] at mem
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨amount,_,call⟩ := returned call
  obtain ⟨paid,_,pay,bill,iff,_⟩ := allocated w amount
  simp only [pay,bind_ok] at call
  cases paid with
  | false =>
    cases Result.ok_injective call
    exact Collected.zero h.storage adv fun clean => (Bool.false_ne_true (iff.mpr clean)).elim
  | true =>
    obtain ⟨ls,push,call⟩ := returned call
    cases Result.ok_injective call
    have lists := Access.Root.appended push
    refine h.publish adv rfl rfl (by simp [lists]) ?_
      (ns := f.names.val) ⟨f.names,by simp [lists],rfl⟩ (names (bill.clean (iff.mp rfl)))
    rintro j ns ⟨vs,get,content⟩
    have earlier := (List.getElem?_eq_some_iff.mp get).choose
    exact ⟨vs,by simp [lists,List.getElem?_append_left earlier,get],content⟩

end RustM4.SourceAdmission.SourceRegionGather
