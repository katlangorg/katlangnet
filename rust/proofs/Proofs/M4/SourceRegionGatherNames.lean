import Proofs.M4.RegionUnion
import Proofs.M4.PostedIndex

/-! The two indices of a union serve different purposes. This file treats
the name index, including the alias read before the first child. A returned
insertion determines membership even when the index had no spare slot. -/

namespace RustM4.SourceAdmission.SourceRegionGather

open Aeneas.Std katlang_kernel RustM2 Structural HostRules
open Ownership (Aligned Entry indexed)
open HostRules.Regions

variable {g : graph.Graph} {s : Order} {l : Option graph.Instance}
    {u v : Group} {m w : Meter} {n : graph.Name} {links : Aliases} {p : Part}

/-- Only the level and the agreement of the name index with the vector
are needed to interpret a returned addition. -/
def Indexed (l : Option graph.Instance) (u : Group) : Prop :=
  u.level = l ∧ Aligned u.seen ∧ ∀ x, Entry u.seen x 0#usize () ↔ x ∈ u.names.val

private theorem recorded (ok : Indexed l u) (call : record u n = .ok v) :
    Indexed l v ∧ ∀ x, x ∈ v.names.val ↔ x ∈ u.names.val ∨ x = n := by
  unfold record at call
  obtain ⟨⟨b,t⟩,put,call⟩ := returned call
  obtain ⟨valid,first,entries,same⟩ := Lookup.posted_unit ok.2.1 put
  cases b with
  | false =>
    have old : n ∈ u.names.val := (ok.2.2 n).mp (by
      by_contra miss
      cases first.mpr miss)
    have eq := same rfl
    subst t
    cases Result.ok_injective call
    exact ⟨ok,fun _ => ⟨.inl,fun h => h.elim id fun e => e.symm ▸ old⟩⟩
  | true =>
    obtain ⟨ns,push,call⟩ := returned call
    cases Result.ok_injective call
    have names := Access.Root.appended push
    exact ⟨⟨ok.1,valid,by simp [entries,ok.2.2,names]⟩,by simp [names]⟩

private theorem added (aligned : Aligned s.members)
    (known : ∀ j, l = some j → Declares g s.members j)
    (ok : Indexed l u) (call : admission.regions.Union.add u s n = .ok v) :
    Indexed l v ∧ ∀ x, x ∈ v.names.val ↔ x ∈ u.names.val ∨ x = n ∧ ¬Hidden g l n := by
  cases l with
  | none =>
    have run : record u n = .ok v := by
      simpa only [admission.regions.Union.add,record,ok.1] using call
    simpa [Hidden] using recorded ok run
  | some j =>
    obtain ⟨o,read,hit⟩ := indexed aligned j n
    rcases known j rfl n o hit with ⟨rfl,miss⟩|⟨a,b,rfl,_,found⟩
    · have run : record u n = .ok v := by
        simpa only [admission.regions.Union.add,record,ok.1,read,bind_ok,
          core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using call
      simpa [Hidden,miss] using recorded ok run
    simp [admission.regions.Union.add,ok.1,read,core.option.Option.is_some] at call
    subst v
    exact ⟨ok,by simp [Hidden,found]⟩

private theorem adding (aligned : Aligned s.members)
    (known : ∀ j, l = some j → Declares g s.members j)
    {it : Iter graph.Name} {ns} (tail : Rest it ns) (ok : Indexed l u)
    (call : admission.regions.Union.join_loop it u s = .ok v) :
    Indexed l v ∧ ∀ x, x ∈ v.names.val ↔ x ∈ u.names.val ∨ x ∈ ns ∧ ¬Hidden g l x := by
  induction ns generalizing it u with
  | nil =>
    rw [admission.regions.Union.join_loop,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨ok,by simp⟩
  | cons a ns ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.regions.Union.join_loop,get,bind_ok] at call
    obtain ⟨_,step,call⟩ := returned call
    obtain ⟨valid,first⟩ := added aligned known ok step
    obtain ⟨final,later⟩ := ih rest valid call
    refine ⟨final,fun x => ?_⟩
    by_cases same : x = a
    · subst x
      simp only [later,first,List.mem_cons]
      tauto
    simp [later,first,same]

theorem joined (aligned : Aligned s.members)
    (known : ∀ j, l = some j → Declares g s.members j)
    {ns : Slice graph.Name} (ok : Indexed l u)
    (call : admission.regions.Union.join u s ns m = .ok (v,w)) :
    Indexed l v ∧ (w.failure = none → m.failure = none ∧
      ∀ x, x ∈ v.names.val ↔ x ∈ u.names.val ∨ x ∈ ns.val ∧ ¬Hidden g l x) := by
  obtain ⟨b,_,pay,adv,_,paid⟩ := charged m (Slice.len ns)
  simp only [admission.regions.Union.join,pay,core.slice.Slice.iter,bind_ok] at call
  cases b with
  | false =>
    cases Result.ok_injective call
    exact ⟨ok,fun clean => (Bool.false_ne_true (paid.mpr clean)).elim⟩
  | true =>
    obtain ⟨_,run,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨valid,names⟩ := adding aligned known (rest_start ns) ok run
    exact ⟨valid,fun clean => ⟨adv.clean clean,names⟩⟩

variable {d : Diagram} {j : graph.Instance}

/-- Preflight gives a finite spine for this target even with pending
bodies elsewhere in the graph. -/
private theorem leading (layout : Layout g .Evaluation d) (here : .Body j ∈ d.nodes)
    (depth : Structural.Below d (.Body j) 300) {a : graph.Algorithm} {t ref flag}
    (read : g.bodies.val[j.val]? = some a) (shape : a.kind = .Alias t ref flag) :
    ∃ o, admission.order.alias_head g j = .ok o ∧ ∀ x, o = some x ↔ Leads g t x := by
  have edge : rowEdge t ∈ d.edges (.Body j) := by
    have kids : Children g false (.Body j) (d.edges (.Body j)) := layout.arcs _ here
    generalize d.edges (.Body j) = es at kids ⊢
    cases kids with
    | body get _ _ =>
      cases read.symm.trans get
      simp [bodyEdges,contents,payload,shape]
  obtain ⟨h,ns,e,path,last⟩ := Admit.Walk.dot_trace layout (layout.closed _ here _ edge)
    (depth.drop edge).2 t rfl
  have unique (x) : Leads g t x ↔ e.term = .Read x := by
    refine ⟨?_,fun form => ⟨h,ns,e,path,last,form⟩⟩
    rintro ⟨_,_,_,other,get,form⟩
    cases (path.same other).1
    cases last.symm.trans get
    exact form
  simp only [admission.order.alias_head,(Admit.body_iff ..).mpr read,bind_ok,shape,
    Admit.Walk.head_loop path,(Admit.expr_iff ..).mpr last]
  cases form : e.term <;> refine ⟨_,rfl,?_⟩ <;> simp [unique,form]

private theorem dependency (layout : Layout g .Evaluation d) (here : .Body j ∈ d.nodes)
    (depth : Structural.Below d (.Body j) 300) (tracked : Tracks g links)
    {o} (call : admission.regions.dependency g links j = .ok o) (x : graph.Name) :
    o = some x ↔ FromAlias g x (.Body j) := by
  unfold admission.regions.dependency at call
  obtain ⟨a,get,call⟩ := returned call
  have read := (Admit.body_iff ..).mp get
  cases shape : a.kind <;> rw [shape] at call
  case Alias t ref flag =>
    obtain ⟨e,expr,call⟩ := returned call
    have atTarget := (Admit.expr_iff ..).mp expr
    obtain ⟨head,run,first⟩ := leading layout here depth read shape
    have rule : FromAlias g x (.Body j) ↔ head = some x ∧ Needs g t x := by
      simp [FromAlias,HostRules.target,body,read,shape,first]
    rw [rule]
    by_cases bare : ∃ k, e.term = .Read k
    · obtain ⟨k,form⟩ := bare
      have answer := (first k).mpr ⟨t,[],e,.head atTarget (by simp [form]),atTarget,form⟩
      obtain ⟨hit,lookup,found⟩ := indexed tracked.ok k 0#usize
      have keep := (found ()).trans (tracked.exactNames k)
      rw [answer]
      cases hit with
      | none =>
        simp [form,lookup,core.option.Option.is_none] at call
        subst o
        refine ⟨by simp,?_⟩
        rintro ⟨same,need⟩
        cases same
        cases keep.mpr (need _ atTarget form)
      | some u =>
        simp [form,lookup,core.option.Option.is_none,run,answer] at call
        subst o
        refine ⟨fun same => ⟨same,?_⟩,And.left⟩
        cases same
        exact fun _ _ _ => keep.mp (by cases u; rfl)
    have need : Needs g t x := by
      intro a' get' form
      cases atTarget.symm.trans get'
      exact (bare ⟨x,form⟩).elim
    have eq : head = o := by
      apply Result.ok_injective
      rw [← run]
      cases form : e.term <;> rw [form] at call <;> try exact call
      exact (bare ⟨_,form⟩).elim
    simp [eq,need]
  all_goals
    change admission.order.alias_head g j = .ok o at call
    rw [admission.order.alias_head,get,bind_ok,shape] at call
    cases Result.ok_injective call
    simp [FromAlias,HostRules.target,body,read,shape]

theorem seeded (layout : Layout g .Evaluation d) (here : p ∈ d.nodes)
    (depth : Structural.Below d p 300) (tracked : Tracks g links)
    (aligned : Aligned s.members) (known : ∀ j, level p = some j → Declares g s.members j)
    (ok : Indexed (level p) u) (empty : u.names.val = [])
    (call : seed u g s links m (level p) = .ok (w,v)) :
    Indexed (level p) v ∧ (w.failure = none →
      ∀ x, x ∈ v.names.val ↔ FromAlias g x p ∧ ¬Hidden g (level p) x) := by
  cases p
  case Body j =>
    unfold seed at call
    simp only [level] at call
    obtain ⟨o,read,call⟩ := returned call
    have first := dependency layout here depth tracked read
    cases o with
    | none =>
      cases Result.ok_injective call
      exact ⟨ok,by simp [empty,← first]⟩
    | some k =>
      obtain ⟨b,z,pay,_,_,paid⟩ := charged m 1#usize
      simp only [pay,bind_ok] at call
      obtain ⟨_,step,call⟩ := returned call
      cases Result.ok_injective call
      cases b with
      | false =>
        cases Result.ok_injective step
        exact ⟨ok,fun clean => (Bool.false_ne_true (paid.mpr clean)).elim⟩
      | true =>
        obtain ⟨valid,names⟩ := added aligned known ok step
        refine ⟨valid,fun _ x => ?_⟩
        by_cases same : x = k
        · subst x
          simp [names,empty,← first]
        simp [names,empty,← first,same,Ne.symm same]
  all_goals
    cases Result.ok_injective call
    exact ⟨ok,by simp [empty,FromAlias]⟩

end RustM4.SourceAdmission.SourceRegionGather
