import Proofs.M4.SourceKeepingBooks
import Proofs.M4.SourceKeepingMeters
import Proofs.M4.SourceKeepingRows
import Proofs.M4.SourceKeepingPlans
import Proofs.M4.SourceRenewingRoom

/-! What a metered rewrite pays for its parameter lists. A new list of a body costs one unit of
storage for each name that the body did not have yet, and the name gets an entry in the table of
lifted names. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open Access.Root
open Ownership (Aligned Entry)
open SourceRecording (Shut Pass Longer Sited Kept Row Step)
open SourceRenewing (left left_later charge)
open SourceChoosing (Later)
open SourceAdmission.SourceBranches SourceScheduledSettlement
open SourceScheduledRewriting (expansion_same)

variable {S : graph.Node → Prop} {N P : Nat} {g g0 g1 h : graph.Graph} {m u : overlay.Map}
  {i : graph.Instance} {e f : rewrite.Rewrites} {x y : budget.Meter} {sc : scope.Scopes}
  {c : signature.Selection} {Q : graph.Patterns → Prop}

/-- Every name that the list `ps` binds has an entry for the body `i`. -/
def Lifted (h : graph.Graph) (e : rewrite.Rewrites) (i : graph.Instance) (ps : graph.Patterns) :
    Prop :=
  ∃ v ys, h.patterns.val[ps.val]? = some v ∧ Patterns.Expansion h v.val ys ∧
    ∀ p ∈ ys, ∀ b, p.kind = .Bind b → ∃ z, Entry e.lifted i b.name z

/-- The entries of the lifted names are paid. While the meter is clean, each body has the list of a
body of `g0`, or all names of its list are lifted. -/
structure Noted (g0 h : graph.Graph) (P : Nat) (e : rewrite.Rewrites) (g : graph.Graph)
    (x : budget.Meter) : Prop where
  table : Aligned e.lifted
  paid : e.lifted.entries.val.length + left x ≤ P
  patterns : g.patterns = h.patterns
  lists : x.failure = none → ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a →
    (∃ b ∈ g0.bodies.val, a.parameters = b.parameters) ∨ Lifted h e i a.parameters

private theorem Lifted.more {ps : graph.Patterns} (a : Lifted h e i ps)
    (keep : ∀ j n z, Entry e.lifted j n z → Entry f.lifted j n z) : Lifted h f i ps := by
  obtain ⟨v,ys,read,flat,all⟩ := a
  exact ⟨v,ys,read,flat,fun p hit b eq => (all p hit b eq).imp fun z seen => keep _ _ z seen⟩

/-- A step that changes no parameter list and lifts no name. -/
private theorem Noted.move (a : Noted g0 h P e g x) (table : f.lifted = e.lifted) (later : Later x y)
    (patterns : g1.patterns = g.patterns) (size : g1.bodies.val.length = g.bodies.val.length)
    (lists : ∀ (i : Nat) b d, g.bodies.val[i]? = some b → g1.bodies.val[i]? = some d →
      d.parameters = b.parameters) : Noted g0 h P f g1 y := by
  refine ⟨table ▸ a.table,?_,patterns.trans a.patterns,fun clean i d read => ?_⟩
  · have := left_later later
    have := a.paid
    rw [table]
    omega
  · have low := (List.getElem?_eq_some_iff.mp read).choose
    have old := List.getElem?_eq_getElem (l := g.bodies.val) (i := i.val) (by omega)
    rw [lists _ _ _ old read]
    exact (a.lists (later.clean clean) i _ old).imp id fun seen => seen.more fun _ _ _ hit =>
      table ▸ hit

/-- The walk of a new list lifts each name of it, or the meter stops. -/
private theorem install_names (most : P ≤ 16777216) :
    ∀ (ys : List graph.Pattern) (w : walk.PatternWalk) (e : rewrite.Rewrites) (x : budget.Meter) q,
      katlang_kernel.rewrite.Rewrites.install_loop g e i x w = .ok q → Patterns.Ready g w ys →
      Aligned e.lifted → e.lifted.entries.val.length + left x ≤ P →
      Later x q.2 ∧ Aligned q.1.lifted ∧ q.1.lifted.entries.val.length + left q.2 ≤ P ∧
        (∀ j n z, Entry e.lifted j n z → Entry q.1.lifted j n z) ∧
        (q.2.failure = none → ∀ p ∈ ys, ∀ b, p.kind = .Bind b →
          ∃ z, Entry q.1.lifted i b.name z) := by
  have fit := RustM3.Driver.platform
  intro ys
  induction ys with
  | nil =>
    intro w e x q run ready table paid
    obtain ⟨d,get,_⟩ := Patterns.advance ready
    rw [katlang_kernel.rewrite.Rewrites.install_loop.eq_def,get,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨.refl x,table,paid,fun _ _ _ hit => hit,fun _ => nofun⟩
  | cons a ys ih =>
    intro w e x q run ready table paid
    obtain ⟨d,get,next⟩ := Patterns.advance ready
    rw [katlang_kernel.rewrite.Rewrites.install_loop.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair,List.head?_cons,List.tail_cons] at next run
    have skip (run : katlang_kernel.rewrite.Rewrites.install_loop g e i x d = .ok q)
        (here : ∀ b, a.kind = .Bind b → ∃ z, Entry e.lifted i b.name z) :
        Later x q.2 ∧ Aligned q.1.lifted ∧ q.1.lifted.entries.val.length + left q.2 ≤ P ∧
          (∀ j n z, Entry e.lifted j n z → Entry q.1.lifted j n z) ∧
          (q.2.failure = none → ∀ p ∈ a::ys, ∀ b, p.kind = .Bind b →
            ∃ z, Entry q.1.lifted i b.name z) := by
      obtain ⟨one,two,three,four,five⟩ := ih d e x q run next table paid
      refine ⟨one,two,three,four,fun clean p hit b eq => ?_⟩
      rcases List.mem_cons.mp hit with rfl | hit
      · exact (here b eq).imp fun z seen => four _ _ z seen
      · exact five clean p hit b eq
    cases kind : a.kind with
    | Bind b =>
      rw [kind] at run
      dsimp only at run
      obtain ⟨o,look,run⟩ := returned run
      obtain ⟨o',again,known⟩ := Ownership.indexed table i b.name
      cases Result.ok_injective (again.symm.trans look)
      split at run
      · rename_i absent
        have absent : o = none := by
          cases o with
          | none => rfl
          | some _ => simp at absent
        obtain ⟨⟨b2,x1⟩,charged,run⟩ := returned run
        simp only [uncurry_apply_pair] at run
        obtain ⟨⟨_,_⟩,again,later,yes,no⟩ := finishes (charge x 1#usize)
        cases Result.ok_injective (again.symm.trans charged)
        have one : (1#usize : Usize).val = 1 := rfl
        split at run
        · rename_i good
          obtain ⟨clean,cost⟩ := yes good
          obtain ⟨⟨fresh,t⟩,put,run⟩ := returned run
          simp only [uncurry_apply_pair] at run
          obtain ⟨fresh',t',again,aligned,new,made⟩ := Ownership.insert table i b.name
            ({owner := i, mode := b.mode} : rewrite.Source) (by omega)
          cases Result.ok_injective (again.symm.trans put)
          have yes : fresh = true := new.mpr fun ⟨z,seen⟩ => by
            have := (known z).mpr seen
            rw [absent] at this
            cases this
          rw [ite_eq_left yes] at made
          obtain ⟨size,entries⟩ := made
          obtain ⟨one,two,three,four,five⟩ := ih d {e with lifted := t} x1 q run next aligned (by
            change t.entries.val.length + _ ≤ _
            rw [size,List.length_append,List.length_singleton]
            omega)
          refine ⟨later.trans one,two,three,fun j n z hit => four j n z ((entries j n z).mpr (.inl hit)),
            fun clean p hit b' eq => ?_⟩
          rcases List.mem_cons.mp hit with rfl | hit
          · cases kind.symm.trans eq
            exact ⟨_,four _ _ _ ((entries _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩))⟩
          · exact five clean p hit b' eq
        · rename_i bad
          have failed := no (Bool.not_eq_true _ ▸ bad)
          obtain ⟨one,two,three,four,five⟩ := ih d e x1 q run next table (by
            have := left_later later
            omega)
          exact ⟨later.trans one,two,three,four,fun clean => absurd (one.clean clean) failed⟩
      · rename_i present
        refine skip run fun b' eq => ?_
        cases kind.symm.trans eq
        cases o with
        | none => simp at present
        | some z => exact ⟨z,(known z).mp rfl⟩
    | _ =>
      rw [kind] at run
      exact skip run fun b eq => by rw [kind] at eq; cases eq

/-- The choice of a parameter list. -/
private theorem Noted.install (a : Noted g0 h P e g x) (most : P ≤ 16777216)
    (known : ∀ p ∈ c.plans.val, ∃ v ys, h.patterns.val[p.parameters.val]? = some v ∧
      Patterns.Expansion h v.val ys)
    (free : ∀ p ∈ c.plans.val, p.own = p.parameters →
      ∃ b ∈ g0.bodies.val, p.parameters = b.parameters)
    (run : katlang_kernel.rewrite.Rewrites.install e g c i x = .ok (f,g1,y)) : Noted g0 h P f g1 y := by
  unfold katlang_kernel.rewrite.Rewrites.install at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact a
  | some k =>
    simp only [fetch,deref_val,bind_ok] at run
    cases plan : c.plans.val[k.val]? with
    | none =>
      rw [plan] at run
      cases Result.ok_injective run
      exact a
    | some p =>
      rw [plan] at run
      dsimp only at run
      have mem := List.mem_of_getElem? plan
      obtain ⟨⟨b,back⟩,edit,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      obtain ⟨read,write⟩ := SourceRecording.edited edit
      obtain ⟨w,eq,bodies⟩ := write {b with parameters := p.parameters}
      rw [eq] at run
      have others {j : graph.Instance} {d : graph.Algorithm} (at_ : w.val[j.val]? = some d) :
          (j = i ∧ d.parameters = p.parameters) ∨ g.bodies.val[j.val]? = some d := by
        rw [bodies,List.getElem?_set] at at_
        split at at_
        · next same =>
          split at at_
          · cases at_
            exact .inl ⟨(UScalar.eq_of_val_eq same).symm,rfl⟩
          · cases at_
        · exact .inr at_
      split at run
      · obtain ⟨cursor,start,run⟩ := returned run
        obtain ⟨⟨f',y'⟩,loop,run⟩ := returned run
        cases Result.ok_injective run
        obtain ⟨v,ys,here,flat⟩ := known p mem
        have same : ({g with bodies := w} : graph.Graph).patterns = h.patterns := a.patterns
        obtain ⟨cursor',again,ready⟩ := Patterns.start (g := {g with bodies := w}) (id := p.parameters)
          (by rw [same]; exact here) (expansion_same same flat)
        cases Result.ok_injective (again.symm.trans start)
        obtain ⟨later,table,paid,keep,names⟩ := install_names most ys cursor e x _ loop ready a.table
          a.paid
        refine ⟨table,paid,a.patterns,fun clean j d at_ => ?_⟩
        rcases others at_ with ⟨rfl,eq⟩ | old
        · rw [eq]
          exact .inr ⟨v,ys,here,flat,names clean⟩
        · exact (a.lists (later.clean clean) j d old).imp id fun seen => seen.more keep
      · rename_i own
        cases Result.ok_injective run
        refine ⟨a.table,a.paid,a.patterns,fun clean j d at_ => ?_⟩
        rcases others at_ with ⟨rfl,eq⟩ | old
        · rw [eq]
          exact .inl (free p mem (UScalar.eq_of_val_eq (by simpa using own)))
        · exact a.lists clean j d old

/-- **Every step of a metered rewrite pays for the names that it lifts.** -/
theorem notes {fs : «structure».Facts} (most : P ≤ 16777216) (plans : ∀ x ∈ c.plans.val, Q x.parameters)
    (known : ∀ p ∈ c.plans.val, ∃ v ys, h.patterns.val[p.parameters.val]? = some v ∧
      Patterns.Expansion h v.val ys)
    (free : ∀ p ∈ c.plans.val, p.own = p.parameters →
      ∃ b ∈ g0.bodies.val, p.parameters = b.parameters) :
    Carries (fun n => n.val < N) sc fs c
      (fun e g m x => Passing S N Q h e g m ∧ Noted g0 h P e g x) where
  occurrence := fun ⟨⟨T,K⟩,note⟩ low call => by
    obtain ⟨T1,K1⟩ := made_occurrence T.placed K low call
    have frame := Framed.occurrence call
    exact ⟨⟨T.step T1,K1⟩,note.move (Booking.occurrence call) (Metering.occurrence call) frame.patterns
      (by rw [T1.bodies]) fun i b d one two => by
        rw [T1.bodies] at two
        cases Option.some.inj (one.symm.trans two)
        rfl⟩
  stopped := fun _ ⟨⟨T,K⟩,note⟩ => ⟨⟨T,K.same rfl rfl⟩,⟨note.table,note.paid,note.patterns,note.lists⟩⟩
  spend := fun ⟨state,note⟩ call => by
    obtain ⟨⟨_,_⟩,again,later,_⟩ := finishes (SourceChoosing.spend_runs _ 1#usize)
    cases Result.ok_injective (again.symm.trans call)
    exact ⟨state,note.move rfl later rfl rfl fun i b d one two => by
      cases Option.some.inj (one.symm.trans two)
      rfl⟩
  install := fun ⟨⟨T,K⟩,note⟩ call => ⟨(pass_install T K plans call).1,note.install most known free call⟩
  publish := fun ⟨⟨T,K⟩,note⟩ call => by
    obtain ⟨T1,G⟩ := T.publish call
    have frame := Access.Placement.Keep.publish _ _ _ _ call
    have here := ((Pass.start (Q := fun _ => False) T.placed T.blank).publish call).1
    exact ⟨⟨T1,K.grow G.any⟩,note.move rfl (.refl _) frame.patterns frame.toStable.fixed.length
      fun i b d one two => (here.lists i b d one two).resolve_right id⟩
  turn := fun ⟨⟨T,K⟩,note⟩ call => by
    obtain ⟨T1,G⟩ := pass_alias T call
    have frame := Access.Placement.Keep.aliasBody _ _ _ _ _ _ call
    have here := (pass_alias (Pass.start (Q := fun _ => False) T.placed T.blank) call).1
    exact ⟨⟨T1,K.grow G.any⟩,note.move rfl (.refl _) frame.patterns frame.toStable.fixed.length
      fun i b d one two => (here.lists i b d one two).resolve_right id⟩

end RustM4.Configured.SourceKeeping
