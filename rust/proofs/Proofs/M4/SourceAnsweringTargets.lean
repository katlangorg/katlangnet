import Proofs.M4.SourceAnsweringPaths

/-! The answer of an open target. Evaluation stores an answer at every node
of the path. A stored answer other than `Pending` leaves no other provider
to any later pass. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure»

/-- A written target of the `open` list of a body. -/
def Target (g : graph.Graph) (i : graph.Instance) (t : graph.Node) : Prop :=
  ∃ a v, g.bodies.val[i.val]? = some a ∧ g.rows.val[a.opens.val]? = some v ∧ t ∈ v.val

/-- The nodes on the path of a target, from the target to its head. -/
inductive Strict (g : graph.Graph) (t : graph.Node) : graph.Node → Prop
  | here : Strict g t t
  | down {n e r w k f} (rest : Strict g t n) (read : g.nodes.val[n.val]? = some e)
      (term : e.term = .Dot r w k none f) : Strict g t r

/-- Every node on the path of a target is an occurrence of the level of this target. -/
structure Rooted (g : graph.Graph) (s : scope.Scopes) : Prop where
  site : ∀ i t x, i ∈ s.order.val → Target g i t → Strict g t x →
    ∃ r, s.sites.val[x.val]? = some (some r) ∧ r.owner = i ∧ r.in_open = true
  listed : ∀ i t x, i ∈ s.order.val → Target g i t → Strict g t x →
    ∃ l, s.levels.val[i.val]? = some l ∧ x ∈ l.occurrences.val

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {W : World}
variable {i : graph.Instance} {t : graph.Node}

/-- The waiting members of a path between the present node and the target. -/
private def Trail (g : graph.Graph) : graph.Node → List graph.Node → graph.Node → Prop
  | cur,[],t => cur = t
  | cur,x::xs,t => (∃ e w k f, g.nodes.val[x.val]? = some e ∧ e.term = .Dot cur w k none f) ∧
      Trail g x xs t

private theorem Trail.strict : ∀ {xs cur}, Trail g cur xs t → Strict g t cur
  | [],_,h => by cases h; exact .here
  | _::_,_,⟨⟨_,_,_,_,read,term⟩,rest⟩ => .down rest.strict read term

private theorem pathed (g : graph.Graph) (t : graph.Node) :
    ∀ steps n xs, Stack steps xs → Trail g n xs t →
      Returns (fun p => ∃ ys e, Stack p.2 ys ∧ Trail g p.1 ys t ∧
        g.nodes.val[p.1.val]? = some e ∧ ∀ r w k x, e.term ≠ .Dot r w k none x)
        (opens.Facts.path_loop g steps n) := by
  apply opens.Facts.path_loop.fixpoint_induct g
    (motive := fun loop => ∀ steps n xs, Stack steps xs → Trail g n xs t →
      Returns (fun p => ∃ ys e, Stack p.2 ys ∧ Trail g p.1 ys t ∧
        g.nodes.val[p.1.val]? = some e ∧ ∀ r w k x, e.term ≠ .Dot r w k none x) (loop steps n))
  · frame_admissible
  intro loop ih steps n xs work trail p run
  dsimp only at run
  obtain ⟨e,read,run⟩ := returned run
  have read := (Admit.expr_iff ..).mp read
  cases term : e.term <;> simp only [term] at run <;>
    try (cases Result.ok_injective run; exact ⟨xs,e,work,trail,read,by simp [term]⟩)
  rename_i r w k a x
  cases a with
  | some _ => cases Result.ok_injective run; exact ⟨xs,e,work,trail,read,by simp [term]⟩
  | none =>
    obtain ⟨_,push,run⟩ := returned run
    exact ih _ _ _ (stack_pushed work push) ⟨⟨e,w,k,x,read,term⟩,trail⟩ _ run

/-- No later pass can find another provider than the stored one. -/
def Opened (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts) : Prop :=
  ∀ i ∈ s.order.val, ∀ t, Target g i t → ∀ r, f.references.val[t.val]? = some r →
    r.open ≠ .Pending → ∀ k, Reach g W false true (Poss f) i t k → r.open = .Provider k

/-- Only references change, and none of them changes its resolution. -/
def Wrote (f x : Facts) : Prop :=
  ∃ rs, x = {f with references := rs} ∧
    ∀ n : Nat, (rs.val[n]?).map (·.resolution) = (f.references.val[n]?).map (·.resolution)

private theorem Wrote.trans {x y : Facts} (h : Wrote f x) (k : Wrote x y) : Wrote f y := by
  obtain ⟨rs,rfl,one⟩ := h
  obtain ⟨us,rfl,two⟩ := k
  exact ⟨us,rfl,fun n => (two n).trans (one n)⟩

private theorem Wrote.write {n : graph.Node} {r back} (run : Facts.at f n = .ok (r,back))
    (v : Reference) (same : v.resolution = r.resolution) : Wrote f (back v) := by
  have read : f.references.val[n.val]? = some r := by
    have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Reference)
        f.references.slice n = .ok (f.references.val[n.val]?,f.references.slice.set_opt n) :=
      RustM3.update _ _
    cases read : f.references.val[n.val]? with
    | none => simp [Facts.at,lift,alloc.vec.Vec.deref_mut,get,read] at run
    | some _ =>
      simp only [Facts.at,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at run
      cases Result.ok_injective run
      rfl
  rw [(SourceLocating.at_write run).2]
  refine ⟨_,rfl,fun m => ?_⟩
  rw [RustM3.write_val,List.getElem?_set]
  split
  · next eq =>
    subst eq
    split
    · simp [read,same]
    · next low => exact absurd (List.getElem?_eq_some_iff.mp read).choose low
  · rfl

private theorem Opened.write (h : Opened g s W f) (rooted : Rooted g s) (mem : i ∈ s.order.val)
    (target : Target g i t) {n : graph.Node} (on : Strict g t n) {r back}
    (run : Facts.at f n = .ok (r,back)) {o : Open}
    (told : Says (Reach g W false true (Known f) i n) (Reach g W false true (Poss f) i n) o) :
    Opened g s W (back {r with «open» := o}) := by
  rw [(SourceLocating.at_write run).2]
  intro i' mem' t' target' r' read live k reach
  change (RustM3.write f.references n {r with «open» := o}).val[t'.val]? = some r' at read
  change Reach g W false true (Poss f) i' t' k at reach
  rw [RustM3.write_val,List.getElem?_set] at read
  split at read
  · next eq =>
    have same : n = t' := UScalar.eq_of_val_eq eq
    subst same
    obtain ⟨one,at1,own1,_⟩ := rooted.site i' n n mem' target' .here
    obtain ⟨two,at2,own2,_⟩ := rooted.site i t n mem target on
    cases Option.some.inj (Option.some.inj (at1.symm.trans at2))
    rw [own1] at own2
    subst own2
    split at read
    · cases read
      exact told.last live k reach
    · cases read
  · exact h i' mem' t' target' r' read live k reach

private theorem answered (aligned : Aligned s.properties) (indexed : Lookup.Indexed g s)
    (table : Aligned f.offered) (world_ : world g s f = W) (rooted : Rooted g s)
    (mem : i ∈ s.order.val) (target : Target g i t) :
    ∀ steps x c o xs cur, Stack steps xs → Trail g cur xs t → Opened g s W x → Wrote f x →
      Says (Reach g W false true (Known f) i cur) (Reach g W false true (Poss f) i cur) o →
      Returns (fun p => Says (Reach g W false true (Known f) i t)
        (Reach g W false true (Poss f) i t) p.1 ∧ Opened g s W p.2.1 ∧ Wrote f p.2.1)
        (opens.Facts.target_loop steps x g s c o) := by
  apply opens.Facts.target_loop.fixpoint_induct g s
    (motive := fun loop => ∀ steps x c o xs cur, Stack steps xs → Trail g cur xs t →
      Opened g s W x → Wrote f x →
      Says (Reach g W false true (Known f) i cur) (Reach g W false true (Poss f) i cur) o →
      Returns (fun p => Says (Reach g W false true (Known f) i t)
        (Reach g W false true (Poss f) i t) p.1 ∧ Opened g s W p.2.1 ∧ Wrote f p.2.1)
        (loop steps x c o))
  · frame_admissible
  intro loop ih steps x c o xs cur work trail held wrote told p run
  have kept := wrote
  obtain ⟨rs,rfl,same⟩ := wrote
  dsimp only at run
  obtain ⟨⟨top,steps1⟩,pop,run⟩ := returned run
  rcases stack_popped work pop with ⟨rfl,rfl,_⟩ | ⟨y,ys,rfl,rfl,rest⟩
  · cases Result.ok_injective run
    cases trail
    exact ⟨told,held,kept⟩
  obtain ⟨⟨e,w,k,z,read,term⟩,up⟩ := trail
  obtain ⟨o1,step,run⟩ := returned run
  obtain ⟨⟨o2,c2⟩,pass,run⟩ := returned run
  obtain ⟨⟨r,back⟩,write,run⟩ := returned run
  have here : world g s {f with references := rs} = W := world_
  have one := Says.stepped (f := {f with references := rs}) (i := i) aligned indexed table read term
    (by rw [here]; exact told) step
  rw [here] at one
  have two := one.namespaced pass
  exact ih _ _ _ _ _ _ rest up (held.write rooted mem target up.strict write two)
    (kept.trans (Wrote.write write _ rfl)) two _ run

/-- Names of the level under work have their present resolution. -/
def Fresh (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts) (i : graph.Instance) :
    Prop :=
  ∀ l, s.levels.val[i.val]? = some l → ∀ n ∈ l.occurrences.val, ∀ e w site r,
    g.nodes.val[n.val]? = some e → e.term = .Read w → s.sites.val[n.val]? = some (some site) →
    f.references.val[n.val]? = some r →
    (site.in_open = true → ∀ m, r.resolution = .Direct m ↔ W.see i w m) ∧
    (site.in_open = false →
      (r.resolution = .Pending ∨ r.resolution = .Missing ∨ r.resolution = .Parameter i) →
      Grows f.prelude.directive s i w)

theorem Fresh.same {x : Facts} (h : Fresh g s W f i) (prelude_ : x.prelude = f.prelude)
    (same : ∀ n : Nat, (x.references.val[n]?).map (·.resolution) =
      (f.references.val[n]?).map (·.resolution)) : Fresh g s W x i := by
  intro l level n mem e w site r read term at_ ref
  rw [prelude_]
  have old := same n.val
  rw [ref] at old
  cases before : f.references.val[n.val]? with
  | none => rw [before] at old; cases old
  | some q =>
    rw [before] at old
    have eq : r.resolution = q.resolution := Option.some.inj old
    rw [eq]
    exact h l level n mem e w site q read term at_ before

/-- The evaluation of a target. -/
theorem targeted (aligned : Aligned s.properties) (indexed : Lookup.Indexed g s)
    (table : Aligned f.offered) (world_ : world g s f = W) (rooted : Rooted g s)
    (mem : i ∈ s.order.val) (target : Target g i t) (held : Opened g s W f)
    (fresh : Fresh g s W f i) {c o x d} (run : opens.Facts.target f g s t c = .ok (o,x,d)) :
    Says (Reach g W false true (Known f) i t) (Reach g W false true (Poss f) i t) o ∧
      Opened g s W x ∧ Wrote f x := by
  rw [opens.Facts.target] at run
  obtain ⟨⟨head,steps⟩,path,run⟩ := returned run
  rw [opens.Facts.path] at path
  obtain ⟨empty,new,path⟩ := returned path
  have start : Stack empty ([] : List graph.Node) := by
    obtain ⟨_,made,good⟩ := RustM4.Stack.fresh graph.Node
    cases Result.ok_injective (made.symm.trans new)
    exact good
  obtain ⟨ys,e,work,trail,read,ends⟩ := pathed g t _ _ _ start rfl _ path
  obtain ⟨o1,first,run⟩ := returned run
  obtain ⟨⟨o2,c2⟩,pass,run⟩ := returned run
  obtain ⟨⟨r,back⟩,write,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨l,level,listed⟩ := rooted.listed i t head mem target trail.strict
  obtain ⟨site,at_,_,inside⟩ := rooted.site i t head mem target trail.strict
  have one : Says (Paths g W false true (Known f) i head)
      (Paths g W false true (Poss f) i head) o1 :=
    headed read ends (fun w r term ref =>
      (fresh l level head listed e w site r read term at_ ref).1 inside) first
  have two := one.namespaced pass
  exact answered aligned indexed table world_ rooted mem target _ _ _ _ _ _ work trail
    (held.write rooted mem target trail.strict write two) (Wrote.write write _ rfl) two _ run

end RustM4.Configured.SourceAnswering
