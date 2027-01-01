import Proofs.M4.SourceSelectingVisits

/-! The reads that a survey adds have registered guards. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceScheduledSettlement SourceChoosing Access.Root

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {N : Nat}
  {c d : signature.Selection} {y : signature.System} {ks : List signature.Key}

/-- The reads of the equations `ks` have guards below `N`. -/
def Guided (N : Nat) (y : signature.System) (ks : List signature.Key) : Prop := ∀ k ∈ ks, ∀ e,
  y.equations.val[k.val]? = some e → ∀ r ∈ e.reads.val, Below N r.guard

private theorem row_role_plain (r : signature.roles.References) (i : graph.Instance) (n : graph.Node) :
    Returns (fun v => ∀ k, v ≠ .Guarded k) (signature.roles.References.row_role r g i n) := by
  intro v run
  unfold signature.roles.References.row_role at run
  have value : ∀ v, Result.ok signature.Role.Value = .ok v → ∀ k, v ≠ .Guarded k := by
    intro v run k
    cases Result.ok_injective run
    intro eq; cases eq
  have call : ∀ v, Result.ok signature.Role.Callable = .ok v → ∀ k, v ≠ .Guarded k := by
    intro v run k
    cases Result.ok_injective run
    intro eq; cases eq
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  cases b with
  | false => exact value v run
  | true =>
    obtain ⟨l,_,run⟩ := returned run
    have single : ∀ v, (if alloc.vec.Vec.len l.written = 1#usize then do
          let a ← graph.Graph.body g i
          let o ← graph.Graph.only g a.output
          if core.option.Option.is_some o then Result.ok signature.Role.Callable else Result.ok signature.Role.Value
        else Result.ok signature.Role.Value) = .ok v → ∀ k, v ≠ .Guarded k := by
      intro v run
      split at run
      · obtain ⟨a,_,run⟩ := returned run
        obtain ⟨o,_,run⟩ := returned run
        split at run
        · exact call v run
        · exact value v run
      · exact value v run
    generalize l.ingress = way at run
    cases way with
    | none => exact single v run
    | some way =>
      cases way with
      | Root =>
        obtain ⟨o,_,run⟩ := returned run
        dsimp only at run
        split at run
        · obtain ⟨o,_,run⟩ := returned run
          cases o with
          | none => exact value v run
          | some raw =>
            obtain ⟨o,_,run⟩ := returned run
            cases o with
            | none => exact value v run
            | some site =>
              dsimp only at run
              split at run
              · exact call v run
              · exact value v run
        · exact value v run
      | _ => exact single v run

theorem order_sound (h : Wired N c.system) (i : graph.Instance) : ∀ (d : signature.Selection) (m : budget.Meter)
    (o : alloc.vec.Vec graph.Node) (j : Usize), d.system = {c.system with uses := d.system.uses} →
      Returns (fun q => Toured N d o.val q.1 q.2.2.val)
        (signature.equations.Selection.references_loop0 d g s f t i m o j) := by
  apply signature.equations.Selection.references_loop0.fixpoint_induct g s f t i
    (motive := fun loop => ∀ d m o j, d.system = {c.system with uses := d.system.uses} →
      Returns (fun q => Toured N d o.val q.1 q.2.2.val) (loop d m o j))
  · frame_admissible
  · intro loop ih d m o j same q run
    obtain ⟨l,_,run⟩ := returned run
    obtain ⟨x,_,run⟩ := returned run
    cases x with
    | none => cases Result.ok_injective run; exact .refl _ _
    | some row =>
      obtain ⟨j1,_,run⟩ := returned run
      obtain ⟨p,_,run⟩ := returned run
      obtain ⟨role,plain,run⟩ := returned run
      obtain ⟨⟨d1,o1,m1⟩,walk,run⟩ := returned run
      have out := row_sound (c := d) (by rw [same]; exact h) p.detected
        (fun k eq => absurd eq (row_role_plain _ _ _ _ plain k)) o m _ walk
      dsimp only at out
      exact out.trans (ih d1 m1 o1 j1 (by rw [out.system,same]) q run)

private theorem edit_written (k : signature.Key) : Returns (fun p => y.equations.val[k.val]? = some p.1 ∧
    ∀ e, p.2 e = {y with equations := (p.2 e).equations} ∧ (p.2 e).equations.val = y.equations.val.set k.val e)
    (signature.System.edit y k) := by
  intro p run
  unfold signature.System.edit at run
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held] at run
  cases at' : y.equations.val[k.val]? with
  | none => simp [at'] at run
  | some x =>
    simp only [at'] at run
    cases Result.ok_injective run
    exact ⟨rfl,fun u => ⟨rfl,RustM3.write_val _ _ _⟩⟩

theorem Guided.set {z : signature.System} (h : Guided N y ks) {k : signature.Key} {e : signature.Equation}
    (write : z.equations.val = y.equations.val.set k.val e) (new : k ∈ ks → ∀ r ∈ e.reads.val, Below N r.guard) :
    Guided N z ks := by
  intro j mem x read r hr
  rw [write,List.getElem?_set] at read
  split at read
  · rename_i eq
    split at read
    · cases read
      have same : k = j := by scalar_tac
      subst same
      exact new mem r hr
    · cases read
  · exact h j mem x read r hr

/-- What one record leaves. -/
private def Recorded (N : Nat) (y : signature.System) (ks : List signature.Key)
    (p : signature.System × scope.Index Unit) : Prop :=
  p.1 = {y with equations := p.1.equations} ∧ Guided N p.1 ks

private theorem record_sound (k : signature.Key) (n : graph.Node) (u : scope.Index Unit)
    (role : ∀ u, y.uses.val[n.val]? = some u → Under N u.role) (h : Guided N y ks) :
    Returns (Recorded N y ks) (signature.equations.System.record y k n u) := by
  have add : ∀ (d : signature.Read) (w : scope.Index Unit) p, Below N d.guard → (do
      let (e,back) ← signature.System.edit y k
      let v ← alloc.vec.Vec.push e.reads d
      Result.ok (back {e with reads := v},w)) = .ok p → Recorded N y ks p := by
    intro d w p low run
    obtain ⟨⟨e,back⟩,edit,run⟩ := returned run
    obtain ⟨read,write⟩ := edit_written k _ edit
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨(write _).1,h.set (write _).2 fun mem r hr => ?_⟩
    have grown := pushed_list push
    simp only [grown,List.mem_append,List.mem_singleton] at hr
    rcases hr with old | rfl
    · exact h k mem e read r old
    · exact low
  have stay : ∀ (w : scope.Index Unit) p, Result.ok (y,w) = .ok p → Recorded N y ks p := by
    intro w p run
    cases Result.ok_injective run
    exact ⟨rfl,h⟩
  intro p run
  unfold signature.equations.System.record at run
  obtain ⟨x,use,run⟩ := returned run
  have here : y.uses.val[n.val]? = some x := by
    unfold signature.System.usage at use
    simp only [deref_val,fetch,bind_ok] at use
    cases at' : y.uses.val[n.val]? with
    | none => simp [at'] at use
    | some v =>
      simp only [at'] at use
      cases Result.ok_injective use
      rfl
  have under := role x here
  generalize x.callee = callee at run
  cases callee with
  | none => exact stay _ p run
  | some i =>
    obtain ⟨z,_,run⟩ := returned run
    cases z with
    | Family _ => exact stay _ p run
    | Absent => exact stay _ p run
    | Known target =>
      generalize x.role = role at run under
      cases role with
      | Callable => exact stay _ p run
      | Value =>
        obtain ⟨o,_,run⟩ := returned run
        dsimp only at run
        split at run
        · obtain ⟨⟨b,w⟩,_,run⟩ := returned run
          cases b with
          | true => exact add _ _ p .none' run
          | false => exact stay _ p run
        · exact stay _ p run
      | Guarded guard =>
        obtain ⟨slot,_,run⟩ := returned run
        obtain ⟨o,_,run⟩ := returned run
        dsimp only at run
        split at run
        · obtain ⟨⟨b,w⟩,_,run⟩ := returned run
          cases b with
          | true => exact add _ _ p (fun j eq => by cases eq; exact under guard rfl) run
          | false => exact stay _ p run
        · exact stay _ p run

private theorem records_sound (k : signature.Key) : ∀ (xs : List graph.Node) (it : Iter graph.Node)
    (z : signature.System) (u : scope.Index Unit), Rest it xs → Guided N z ks →
      (∀ n ∈ xs, ∀ u, z.uses.val[n.val]? = some u → Under N u.role) →
        Returns (fun p => p = {z with equations := p.equations} ∧ Guided N p ks)
          (signature.equations.Selection.references_loop1 it z k u) := by
  intro xs
  induction xs with
  | nil =>
    intro it z u rest h role p run
    rw [signature.equations.Selection.references_loop1.eq_def,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl,h⟩
  | cons n xs ih =>
    intro it z u rest h role p run
    obtain ⟨j,next,tail⟩ := more rest
    rw [signature.equations.Selection.references_loop1.eq_def,next,bind_ok] at run
    obtain ⟨⟨z1,w⟩,record,run⟩ := returned run
    obtain ⟨kept,h1⟩ := record_sound k n u (role n (by simp)) h _ record
    dsimp only at kept h1
    have uses : z1.uses = z.uses := by rw [kept]
    obtain ⟨kept',h2⟩ := ih j z1 w tail h1 (fun n mem => by rw [uses]; exact role n (by simp [mem])) p run
    exact ⟨by rw [kept',kept],h2⟩

/-- What a survey leaves of the guards. -/
structure Watched (N : Nat) (ks : List signature.Key) (d : signature.Selection) : Prop where
  wired : Wired N d.system
  guided : Guided N d.system ks

theorem references_sound (h : Watched N ks c) (i : graph.Instance) (m : budget.Meter) :
    Returns (fun q => Watched N ks q.1) (signature.equations.Selection.references c g s f t i m) := by
  intro q run
  unfold signature.equations.Selection.references at run
  obtain ⟨b,_,run⟩ := returned run
  cases b with
  | true => cases Result.ok_injective run; exact h
  | false =>
    obtain ⟨⟨d,m1,o⟩,walk,run⟩ := returned run
    have tour := order_sound h.wired i c m _ _ rfl _ walk
    dsimp only at tour
    have wired := tour.wired h.wired
    have guided : Guided N d.system ks := by rw [tour.system]; exact h.guided
    have roles := tour.roles (fun n mem => by simp at mem)
    have put : ∀ z : signature.System, Wired N z → Guided N z ks → ∀ q, (do
        let (s,back) ← lift (alloc.vec.Vec.deref_mut z.rows)
        let (o1,get) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec graph.Node)) s i
        match o1 with
        | none => Result.ok (({d with system := {z with rows := back (get none)}} : signature.Selection),m1)
        | some _ => Result.ok (({d with system := {z with rows := back (get (some o))}} : signature.Selection),m1)) =
          .ok q → Watched N ks q.1 := by
      intro z one two q run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨o1,_⟩,_,run⟩ := returned run
      cases o1 <;> (cases Result.ok_injective run; exact ⟨one,two⟩)
    obtain ⟨a,_,run⟩ := returned run
    cases a with
    | none => exact put d.system wired guided q run
    | some k =>
      obtain ⟨u,_,run⟩ := returned run
      simp only [core.slice.Slice.iter,bind_ok] at run
      obtain ⟨z,record,run⟩ := returned run
      obtain ⟨kept,guided'⟩ := records_sound k o.val _ d.system u (by simpa using rest_start (alloc.vec.Vec.deref o))
        guided roles z record
      exact put z (by rw [kept]; exact wired) guided' q run

theorem survey_sound (h : Watched N ks c) (keys : Slice signature.Key) (m : budget.Meter) :
    Returns (fun q => Watched N ks q.1) (signature.equations.Selection.survey c g s f t keys m) := by
  have loop : ∀ (xs : List signature.Key) (it : Iter signature.Key) (c : signature.Selection) (m : budget.Meter),
      Rest it xs → Watched N ks c →
        Returns (fun q => Watched N ks q.1) (signature.equations.Selection.survey_loop it c g s f t m) := by
    intro xs
    induction xs with
    | nil =>
      intro it c m rest h q run
      rw [signature.equations.Selection.survey_loop.eq_def,exhausted rest,bind_ok] at run
      cases Result.ok_injective run
      exact h
    | cons k xs ih =>
      intro it c m rest h q run
      obtain ⟨j,next,tail⟩ := more rest
      rw [signature.equations.Selection.survey_loop.eq_def,next,bind_ok] at run
      obtain ⟨e,_,run⟩ := returned run
      obtain ⟨⟨d,m1⟩,refs,run⟩ := returned run
      exact ih j d m1 tail (references_sound h e.owner m _ refs) q run
  intro q run
  unfold signature.equations.Selection.survey at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at run
  exact loop keys.val _ c m (by simpa using rest_start keys) h q run

end RustM4.Configured.SourceSelecting
