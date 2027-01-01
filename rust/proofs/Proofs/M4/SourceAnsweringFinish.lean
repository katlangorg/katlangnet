import Proofs.M4.SourceAnsweringReads
import Proofs.M4.RootSettle

/-! The stages after the solver keep the saved answers. The last projection adds
final answers. The other stages change no provider, no answer and no
declaration. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {g : graph.Graph} {s t : scope.Scopes} {f x y : Facts} {i : graph.Instance}
  {c d : Changes} {m u : budget.Meter}

/-- What the saved answers read is unchanged. -/
private structure Steady (f x : Facts) : Prop where
  offered : x.offered = f.offered
  absent : x.absent = f.absent
  offers : x.offers = f.offers
  sums : ∀ (n : Nat) a, x.summaries.val[n]? = some a →
    ∃ b, f.summaries.val[n]? = some b ∧ a.providers = b.providers ∧ a.closed = b.closed
  back : ∀ (n : Nat) b, f.summaries.val[n]? = some b →
    ∃ a, x.summaries.val[n]? = some a ∧ a.providers = b.providers ∧ a.closed = b.closed

private theorem Calm.steady (h : Calm f x) : Steady f x := by
  refine ⟨h.offered,h.absent,h.offers,fun n a read => ?_,fun n b read => ?_⟩
  · obtain ⟨b,old,eq⟩ := h.sum read
    simp only [core,Prod.mk.injEq] at eq
    exact ⟨b,old,eq.1,eq.2.1⟩
  · obtain ⟨a,new,eq⟩ := h.symm.sum read
    simp only [core,Prod.mk.injEq] at eq
    exact ⟨a,new,eq.1.symm,eq.2.1.symm⟩

/-- The tables that the saved answers read are in order, and the answers are final. -/
structure Fine (g : graph.Graph) (s : scope.Scopes) (f : Facts) : Prop where
  ready : Ready g s f
  stocked : Stocked g s f

private theorem Fine.steady (h : Fine g s f) (k : Steady f x) : Fine g s x := by
  refine ⟨⟨h.ready.properties,h.ready.indexed,by rw [k.offered]; exact h.ready.offered,?_⟩,
    by rw [k.offers]; exact h.stocked.provided,by rw [k.absent]; exact h.stocked.absent,
    by rw [k.offers]; exact h.stocked.answers,?_,?_,?_⟩
  · intro n v read
    rw [k.offers] at read
    exact ⟨(h.ready.told n v read).1,fun j m show_ =>
      (h.ready.told n v read).2 j m ((shown_same rfl k.offered).mpr show_)⟩
  · intro i a read
    obtain ⟨b,old,eq,_⟩ := k.sums i.val a read
    unfold Lookup.keys
    rw [eq,k.offers]
    exact h.stocked.lists i b old
  · intro i n a out read j mem m show_
    obtain ⟨b,old,eq,_⟩ := k.sums i.val a read
    rw [k.absent] at out
    unfold Lookup.keys at mem
    rw [eq] at mem
    exact h.stocked.quiet i n b out old j mem m ((shown_same rfl k.offered).mpr show_)
  · intro i n r hit
    rw [k.offers] at hit
    obtain ⟨b,old,rest⟩ := h.stocked.sure i n r hit
    obtain ⟨a,new,eq,same⟩ := k.back i.val b old
    refine ⟨a,new,rest.imp ?_ ?_⟩
    · rintro ⟨closed,ms,offers,eq'⟩
      exact ⟨same.trans closed,ms,by rw [eq]; exact (offers_same rfl k.offered).mp offers,eq'⟩
    · rintro ⟨out,eq'⟩
      exact ⟨by rw [k.absent]; exact out,eq'⟩

/-- The saved answers read the scopes through the declarations alone. -/
theorem Fine.scoped (h : Fine g s f) (own : t.properties = s.properties) : Fine g t f := by
  refine ⟨⟨by rw [own]; exact h.ready.properties,?_,h.ready.offered,?_⟩,h.stocked.provided,
    h.stocked.absent,h.stocked.answers,h.stocked.lists,?_,?_⟩
  · intro i n m hit
    rw [own] at hit
    exact h.ready.indexed i n m hit
  · intro n v read
    exact ⟨(h.ready.told n v read).1,fun j m show_ =>
      (h.ready.told n v read).2 j m ((shown_same own rfl).mpr show_)⟩
  · intro i n a out read j mem m show_
    exact h.stocked.quiet i n a out read j mem m ((shown_same own rfl).mpr show_)
  · intro i n r hit
    obtain ⟨b,old,rest⟩ := h.stocked.sure i n r hit
    refine ⟨b,old,rest.imp_left ?_⟩
    rintro ⟨closed,ms,offers,eq⟩
    exact ⟨closed,ms,(offers_same own rfl).mp offers,eq⟩

private theorem marking (g : graph.Graph) (s : scope.Scopes) (f : Facts) :
    ∀ steps x c o, (∃ rs, x = {f with references := rs}) →
      Returns (fun p => ∃ rs, p.2.1 = {f with references := rs})
        (opens.Facts.target_loop steps x g s c o) := by
  apply opens.Facts.target_loop.fixpoint_induct g s
    (motive := fun loop => ∀ steps x c o, (∃ rs, x = {f with references := rs}) →
      Returns (fun p => ∃ rs, p.2.1 = {f with references := rs}) (loop steps x c o))
  · frame_admissible
  intro loop ih steps x c o h p run
  dsimp only at run
  obtain ⟨⟨top,steps1⟩,_,run⟩ := returned run
  cases top with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨r,back⟩,write,run⟩ := returned run
    refine ih _ _ _ _ ?_ _ run
    obtain ⟨rs,rfl⟩ := h
    rw [(at_read write).2]
    exact ⟨_,rfl⟩

private theorem marked_target {n : graph.Node} {o}
    (run : opens.Facts.target f g s n c = .ok (o,x,d)) : ∃ rs, x = {f with references := rs} := by
  rw [opens.Facts.target] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨r,back⟩,write,run⟩ := returned run
  refine marking g s f _ _ _ _ ?_ _ run
  rw [(at_read write).2]
  exact ⟨_,rfl⟩

private theorem Fine.refs (h : Fine g s f) {rs} : Fine g s {f with references := rs} :=
  h.steady ⟨rfl,rfl,rfl,fun _ a read => ⟨a,read,rfl,rfl⟩,fun _ b read => ⟨b,read,rfl,rfl⟩⟩

private theorem last_targets (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x c, Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ x →
      Returns (fun p => Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ p.1)
        (project_final_loop0_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x c) := by
  apply project_final_loop0_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x c, Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ x →
      Returns (fun p => Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ p.1) (loop it x c))
  · frame_admissible
  intro loop ih it x c h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
    obtain ⟨rs,eq⟩ := marked_target step
    exact ih j _ _ (by rw [eq]; exact h.refs) _ run

private theorem last_levels (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x m, Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ x →
      Returns (fun p => Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ p.1)
        (project_final_loop0 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m) := by
  apply project_final_loop0.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x m, Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ x →
      Returns (fun p => Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ p.1) (loop it x m))
  · frame_admissible
  intro loop ih it x m h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨yes,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    case isFalse => cases Result.ok_injective run; exact h
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨c,begun,run⟩ := returned run
    obtain ⟨⟨x1,_⟩,step,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨x2,_⟩,targets,run⟩ := returned run
    obtain ⟨⟨go,_⟩,_,run⟩ := returned run
    have quiet : c.answers.val = [] := by
      unfold solve.Changes.new at begun
      cases Result.ok_injective begun
      rfl
    obtain ⟨y,stores,_,calm,_,_⟩ := projection h.ready h.stocked rfl quiet step
    have one : Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ x1 :=
      Fine.steady ⟨stores.ready h.ready,stores.stocked h.stocked⟩ calm.steady
    have two := last_targets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ one _ targets
    simp only [uncurry_apply_pair] at run
    split at run
    · exact ih j _ _ two _ run
    · cases Result.ok_injective run
      exact two

private theorem endpoint {n : graph.Node} {e : Endpoint} (h : Calm f x)
    (run : queries.Facts.set_endpoint x g i n e = .ok y) : Calm f y := by
  unfold queries.Facts.set_endpoint at run
  obtain ⟨⟨z,j⟩,first,run⟩ := returned run
  obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
  cases Result.ok_injective run
  have one : Calm f z := by
    cases e with
    | Body b =>
      obtain ⟨_,named,first⟩ := returned first
      cases Result.ok_injective first
      split at named
      · obtain ⟨o,_,named⟩ := returned named
        obtain ⟨⟨b,_⟩,inner,named⟩ := returned named
        cases Result.ok_injective named
        exact h.edit inner {b with naming := o} rfl
      · cases Result.ok_injective named
        exact h
    | Pending | Refused | Runtime _ => cases Result.ok_injective first; exact h
  exact one.edit edit _ rfl

private theorem recovering (f : Facts) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Calm f x → Returns (Calm f) (deferred.Facts.recover_opened_loop it x g
      v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply deferred.Facts.recover_opened_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Calm f x → Returns (Calm f) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih j x h _ run
    obtain ⟨a,_,run⟩ := returned run
    split at run
    · exact ih j x h _ run
    split at run
    case isFalse => exact ih j x h _ run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case isFalse => exact ih j x h _ run
    cases row : a.row with
    | none => rw [row] at run; exact ih j x h _ run
    | some n =>
      rw [row] at run
      obtain ⟨r,_,run⟩ := returned run
      split at run <;> try exact ih j x h _ run
      split at run
      · exact ih j x h _ run
      obtain ⟨q,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      case isFalse => exact ih j x h _ run
      obtain ⟨⟨b,_⟩,edit,run⟩ := returned run
      obtain ⟨_,last,run⟩ := returned run
      exact ih j _ (endpoint (h.edit edit {b with link := .Target q.body} rfl) last) _ run

/-- The end of the solver keeps the saved answers. -/
theorem Fine.finished (h : Fine g s f) (run : solve.finish g s f m = .ok (t,x,u)) :
    Fine g t x := by
  unfold solve.finish at run
  obtain ⟨⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6,complete⟩,heads,run⟩ := returned run
  have own : i2 = s.properties :=
    (Settlement.Trace.heads s g f s true 0#usize (.refl s) _ heads).properties
  have h : Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ f := h.scoped own
  obtain ⟨⟨f1,m1⟩,project,run⟩ := returned run
  have one : Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ f1 := by
    unfold project_final at project
    obtain ⟨_,_,project⟩ := returned project
    exact last_levels _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ project
  have mark : ∀ {z} {b : Bool}, Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ z →
      Fine g ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ {z with settled := b} := fun h =>
    h.steady ⟨rfl,rfl,rfl,fun _ a read => ⟨a,read,rfl,rfl⟩,fun _ b read => ⟨b,read,rfl,rfl⟩⟩
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run
    exact one
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run
      exact mark one
    · obtain ⟨f2,recover,run⟩ := returned run
      cases Result.ok_injective run
      unfold deferred.Facts.recover_opened at recover
      obtain ⟨_,_,recover⟩ := returned recover
      exact mark (one.steady
        (recovering f1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.refl f1) _ recover).steady)
  · cases Result.ok_injective run
    exact mark one

/-- The pass that orders inputs changes nothing that the proof reads, except for
the flag that an argument was spread. -/
private def Placed (f x : Facts) : Prop := ∃ b, Calm {f with spreads := b} x

private theorem Placed.calm (h : Placed f x) (k : Calm x y) : Placed f y := by
  obtain ⟨b,h⟩ := h
  exact ⟨b,h.trans k⟩

private theorem spreads_inner (g : graph.Graph) (f : Facts) : ∀ it x, Placed f x →
    Returns (Placed f) (order.Facts.order_inputs_loop0_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Placed f x → Returns (Placed f) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · refine ih j {x with spreads := true} ?_ _ run
      obtain ⟨_,h⟩ := h
      exact ⟨true,h.prelude,h.offered,h.absent,h.offers,h.refs,h.sums⟩
    exact ih j x h _ run

private theorem spreads_outer (g : graph.Graph) (f : Facts) : ∀ it x, Placed f x →
    Returns (Placed f) (order.Facts.order_inputs_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Placed f x → Returns (Placed f) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,inner,run⟩ := returned run
    exact ih j _ (spreads_inner g f _ _ h _ inner) _ run

private theorem lowering (g : graph.Graph) (s : scope.Scopes) (f : Facts) : ∀ it x, Calm f x →
    Returns (Calm f) (order.Facts.order_loop it x g s) := by
  apply order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it x, Calm f x → Returns (Calm f) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih j x h _ run
    | some v =>
      obtain ⟨⟨r,_⟩,at_,run⟩ := returned run
      exact ih j _ (h.write at_ {r with lowered := some v} rfl rfl) _ run

/-- The pass over the votes changes only the order of the inputs. -/
theorem calm_reorder (run : inputs.Facts.reorder_inputs f g s i = .ok x) : Calm f x := by
  unfold inputs.Facts.reorder_inputs at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,keep,run⟩ := returned run
  have first : Calm f y := by
    split at keep
    · obtain ⟨_,_,keep⟩ := returned keep
      cases Result.ok_injective keep
      exact .refl f
    cases Result.ok_injective keep
    exact .refl f
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨a,_⟩,last,run⟩ := returned run
  cases Result.ok_injective run
  exact first.edit last {a with inputs := v} rfl

private theorem arranging (run : order.Facts.order f g s i = .ok x) : Calm f x := by
  unfold order.Facts.order at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,loop,run⟩ := returned run
  have h := lowering g s f _ _ (.refl f) _ loop
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,write,run⟩ := returned run
  have h := h.edit write {y with detected := v} rfl
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · exact h.trans (calm_reorder run)
  cases Result.ok_injective run
  exact h

private theorem each_body (f : Facts) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Placed f x → Returns (Placed f) (order.Facts.order_inputs_loop1 it x g
      v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply order.Facts.order_inputs_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it x, Placed f x → Returns (Placed f) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,one,run⟩ := returned run
    exact ih j _ (h.calm (arranging one)) _ run

/-- Ordered inputs keep the saved answers. -/
theorem Fine.ordered (h : Fine g s f) (run : order.Facts.order_inputs f g s = .ok (x,t)) :
    Fine g t x := by
  have own := (Settlement.Trace.order_inputs s g f s (.refl s) _ run).properties
  unfold order.Facts.order_inputs at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,two,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨b,calm⟩ := each_body (g := g) f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (spreads_outer g f _ _ ⟨f.spreads,.refl f⟩ _ one) _ two
  refine Fine.scoped ?_ own
  exact Fine.steady (h.steady (x := {f with spreads := b}) ⟨rfl,rfl,rfl,
    fun _ a read => ⟨a,read,rfl,rfl⟩,fun _ b read => ⟨b,read,rfl,rfl⟩⟩) calm.steady

/-- The flags of uncertain opens keep the saved answers. -/
theorem Fine.verdicts (h : Fine g s f) (run : deferred.Facts.opened_verdicts x g s = .ok t) :
    Fine g t f :=
  h.scoped (Settlement.Trace.opened s g x s (.refl s) _ run).properties

end RustM4.Configured.SourceAnswering
