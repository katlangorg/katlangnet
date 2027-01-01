import Proofs.M4.SourceRecordingKept

/-! Registering a body changes its identity only. The walk meets a program that
differs from the resolved one in the identities of the bodies behind it. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2 Structural Written Written.Keys
open SourceScheduledSettlement (returns finishes via index_runs)
open SourceScheduledReports SourceScheduledChecks
open Access.Placement (unstamped)
open Clauses.CopyKeys (Ready)

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h k : graph.Graph} {p : Part} {es : List Arc} {s : admission.written.Shapes}
  {i : graph.Instance} {a b : graph.Algorithm}

/-- Two programs that differ in identities only. -/
def Same (g h : graph.Graph) : Prop :=
  ∃ v w, h = {g with bodies := v, next_identity := w} ∧
    v.val.map unstamped = g.bodies.val.map unstamped

theorem Same.refl (g : graph.Graph) : Same g g := ⟨g.bodies,g.next_identity,rfl,rfl⟩

theorem Same.trans (one : Same g h) (two : Same h k) : Same g k := by
  obtain ⟨v,w,rfl,first⟩ := one
  obtain ⟨x,y,rfl,second⟩ := two
  exact ⟨x,y,rfl,second.trans first⟩

theorem Same.symm (one : Same g h) : Same h g := by
  obtain ⟨v,w,rfl,first⟩ := one
  exact ⟨g.bodies,g.next_identity,rfl,first.symm⟩

private theorem stamped (eq : unstamped b = unstamped a) : b = {a with identity := b.identity} := by
  cases a
  cases b
  simp only [unstamped,graph.Algorithm.mk.injEq,true_and] at eq ⊢
  exact eq

theorem Same.body (S : Same g h) {j : Nat} (read : g.bodies.val[j]? = some a) :
    ∃ x, h.bodies.val[j]? = some {a with identity := x} := by
  obtain ⟨v,w,rfl,fields⟩ := S
  have at_ := congrArg (·[j]?) fields
  simp only [List.getElem?_map,read,Option.map_some,Option.map_eq_some_iff] at at_
  obtain ⟨b,read',eq⟩ := at_
  exact ⟨b.identity,by rw [← stamped eq]; exact read'⟩

/-- New identities leave the children of every part. -/
theorem Same.children (S : Same g h) {last} (read : Children g last p es) : Children h last p es := by
  have members {is ms} (rel : List.Forall₂ (memberEdge g) is ms) :
      List.Forall₂ (memberEdge h) is ms := by
    refine rel.imp fun i e edge => ?_
    obtain ⟨q,x,member,read,rfl⟩ := edge
    obtain ⟨y,read'⟩ := S.body read
    obtain ⟨v,w,rfl,_⟩ := S
    exact ⟨q,_,member,read',rfl⟩
  cases read with
  | @body _ a ms read rel small =>
    obtain ⟨y,read'⟩ := S.body read
    exact .body (a := {a with identity := y}) read' (members rel) small
  | @level _ _ a ms at_ read rel small =>
    obtain ⟨y,read'⟩ := S.body read
    obtain ⟨v,w,rfl,_⟩ := S
    exact .level (a := {a with identity := y}) at_ read' (members rel) small
  | expr read parts =>
    obtain ⟨v,w,rfl,_⟩ := S
    exact .expr read parts
  | rows read =>
    obtain ⟨v,w,rfl,_⟩ := S
    exact .rows read
  | patterns read =>
    obtain ⟨v,w,rfl,_⟩ := S
    exact .patterns read
  | head => exact .head

theorem Same.available (S : Same g h) (known : AvailablePart g s p) : AvailablePart h s p := by
  cases p with
  | Body i =>
    refine ⟨known.1,fun b read kind => ?_⟩
    obtain ⟨y,read'⟩ := S.symm.body read
    exact known.2 _ read' kind
  | _ => exact known

theorem Same.ready (S : Same g h) (ready : Ready g s es) : Ready h s es := by
  intro e hit
  have old := ready e hit
  revert old
  cases e.part with
  | Body i =>
    rintro ⟨a,read⟩
    obtain ⟨y,read'⟩ := S.body read
    exact ⟨_,read'⟩
  | _ => exact id

theorem Same.room (S : Same g h) {acc} (room : Written.Keys.Room g acc) : Written.Keys.Room h acc := by
  have old {b} (hit : b ∈ h.bodies.val) : ∃ a ∈ g.bodies.val, a.properties = b.properties ∧
      a.arms = b.arms := by
    obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨y,read'⟩ := S.symm.body read
    exact ⟨_,List.mem_of_getElem? read',rfl,rfl⟩
  refine ⟨fun b hit => ?_,fun b hit => ?_,?_,?_⟩
  · obtain ⟨a,mem,eq,_⟩ := old hit
    exact eq ▸ room.declarations a mem
  · obtain ⟨a,mem,_,eq⟩ := old hit
    exact eq ▸ room.branches a mem
  · obtain ⟨v,w,rfl,_⟩ := S
    exact room.patterns
  · obtain ⟨v,w,rfl,_⟩ := S
    exact room.comparisons

/-- The tables of a history between two parts. -/
structure Ajar (h : admission.history.History) (k : Nat) : Prop where
  exact : Catalogued h.exact
  original : Aligned h.original
  unloaded : Aligned h.unloaded
  few : Small h.variations k

/-- The new identity of one body. -/
private theorem renamed {H : admission.history.History} {n : Nat} (T : Ajar H n)
    (body : g.bodies.val[i.val]? = some a) (fine : Catalogued s) (space : n < Usize.max)
    (word form : Usize) :
    (do
      let o ← scope.Index.get H.variations word form
      let (i1,g1,identity) ←
        match o with
        | none => do
          let (fresh,g2) ← graph.Graph.fresh g
          let (_,i2) ← scope.Index.insert H.variations word form fresh
          Result.ok (i2,g2,fresh)
        | some prior => Result.ok (H.variations,g,prior)
      let (a2,edit_back) ← graph.Graph.edit g1 i
      Result.ok (({H with exact := s, variations := i1} : admission.history.History),
        edit_back {a2 with identity})) ⦃ q => Same g q.2 ∧ Ajar q.1 (n+1) ∧ q.1.exact = s ⦄ := by
  have write (w : graph.Identity) (x : graph.Identity) (t : scope.Index graph.Identity)
      (small : Small t (n+1)) :
      (do
        let (a2,edit_back) ← graph.Graph.edit {g with next_identity := w} i
        Result.ok (({H with exact := s, variations := t} : admission.history.History),
          edit_back {a2 with identity := x}))
          ⦃ q => Same g q.2 ∧ Ajar q.1 (n+1) ∧ q.1.exact = s ⦄ := by
    have edit := Lowering.edit (g := {g with next_identity := w}) body
    rw [edit,bind_ok]
    refine returns rfl ⟨⟨_,w,rfl,?_⟩,⟨fine,T.original,T.unloaded,small⟩,rfl⟩
    dsimp only
    rw [RustM3.write_val,List.map_set]
    obtain ⟨low,at_⟩ := List.getElem?_eq_some_iff.mp body
    have : unstamped {a with identity := x} = (g.bodies.val.map unstamped)[i.val]'(by simpa) := by
      rw [List.getElem_map,at_]
      rfl
    rw [this,List.set_getElem_self]
  go index_runs T.few.1 word form as o _
  cases o with
  | some prior =>
    dsimp only
    rw [bind_ok]
    exact write g.next_identity prior H.variations ⟨T.few.1,T.few.2.trans (Nat.le_succ _)⟩
  | none =>
    dsimp only [graph.Graph.fresh,lift]
    obtain ⟨⟨_,t⟩,put,small⟩ := finishes (T.few.add space word form g.next_identity)
    simp only [bind_ok,uncurry_apply_pair,put]
    exact write _ g.next_identity t small

/-- One registered body. -/
theorem register_runs {H : admission.history.History} {n : Nat} {ms} (T : Ajar H n)
    (body : g.bodies.val[i.val]? = some a) (ready : Ready g H.exact (bodyEdges a ms true))
    (own : AvailablePart g H.exact (.Body i)) (space : n < Usize.max)
    (room : H.exact.classes.keys.val.length < Usize.max) :
    admission.history.History.register H g i ⦃ q => Same g q.2 ∧ Ajar q.1 (n+1) ∧
      q.1.exact.table = H.exact.table ∧
      q.1.exact.classes.keys.val.length ≤ H.exact.classes.keys.val.length + 1 ⦄ := by
  have still : Same g g ∧ Ajar H (n+1) ∧ H.exact.table = H.exact.table ∧
      H.exact.classes.keys.val.length ≤ H.exact.classes.keys.val.length + 1 :=
    ⟨.refl g,⟨T.exact,T.original,T.unloaded,T.few.1,T.few.2.trans (Nat.le_succ _)⟩,rfl,Nat.le_succ _⟩
  unfold admission.history.History.register
  rw [(Admit.body_iff ..).mpr body,bind_ok]
  go index_runs T.original i 0#usize as o _
  cases o with
  | none => exact returns rfl still
  | some original =>
    dsimp only
    rw [bind_ok]
    split
    · exact returns rfl still
    go form_runs T.exact body ready own room as ⟨form,s⟩ ⟨fine,same,grown⟩
    dsimp only at fine same grown
    simp only [uncurry_apply_pair]
    have onward : ∀ word form : Usize, (do
        let o ← scope.Index.get H.variations word form
        let (i1,g1,identity) ←
          match o with
          | none => do
            let (fresh,g2) ← graph.Graph.fresh g
            let (_,i2) ← scope.Index.insert H.variations word form fresh
            Result.ok (i2,g2,fresh)
          | some prior => Result.ok (H.variations,g,prior)
        let (a2,edit_back) ← graph.Graph.edit g1 i
        Result.ok (({H with exact := s, variations := i1} : admission.history.History),
          edit_back {a2 with identity})) ⦃ q => Same g q.2 ∧ Ajar q.1 (n+1) ∧
            q.1.exact.table = H.exact.table ∧
            q.1.exact.classes.keys.val.length ≤ H.exact.classes.keys.val.length + 1 ⦄ := by
      intro word form
      obtain ⟨q,run,one,two,eq⟩ := finishes (renamed T body fine space word form)
      exact returns run ⟨one,two,eq ▸ same,eq ▸ grown⟩
    split
    · go index_runs T.unloaded i 0#usize as x _
      split
      · exact returns rfl ⟨.refl g,⟨fine,T.original,T.unloaded,T.few.1,T.few.2.trans (Nat.le_succ _)⟩,
          same,grown⟩
      exact onward _ _
    exact onward _ _

end RustM4.Configured.SourceRecording
