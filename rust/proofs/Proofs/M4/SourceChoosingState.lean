import Proofs.M4.SourceChoosingRefs
import Proofs.M4.Patterns

/-! The state of a selection while its tables fit the program: every key,
body, expression and parameter list that it names is stored. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

/-- Every stored parameter list can be walked to its end. -/
def Lists (g : graph.Graph) : Prop := ∀ v ∈ g.patterns.val, ∃ xs, Patterns.Expansion g v.val xs

/-- A target names an equation or a stored list. -/
def Aimed (g : graph.Graph) (k : Nat) : signature.Target → Prop
  | .Equation e => e.val < k
  | .External ps => ps.val < g.patterns.val.length

/-- What a system names is stored. -/
structure Fit (g : graph.Graph) (y : signature.System) : Prop where
  uses : y.uses.val.length = g.nodes.val.length
  signatures : y.signatures.val.length = g.bodies.val.length
  rows : y.rows.val.length = g.bodies.val.length
  known : ∀ x, signature.Signature.Known x ∈ y.signatures.val → Aimed g y.equations.val.length x
  callees : ∀ u ∈ y.uses.val, ∀ i, u.callee = some i → i.val < g.bodies.val.length
  owners : ∀ e ∈ y.equations.val, e.owner.val < g.bodies.val.length ∧ e.own.val < g.patterns.val.length
  reads : ∀ e ∈ y.equations.val, ∀ r ∈ e.reads.val, r.reference.val < g.nodes.val.length ∧
    r.identity.val < g.bodies.val.length ∧ Aimed g y.equations.val.length r.target

/-- A selection whose system fits, and whose answers are stored lists. -/
structure Good (g : graph.Graph) (c : signature.Selection) : Prop where
  system : Fit g c.system
  answers : ∀ a, some a ∈ c.answers.val →
    a.joined.val < g.patterns.val.length ∧ a.patterns.val < g.patterns.val.length
  gates : Aligned c.gates

/-- Only the recorded uses and the asked gates differ. -/
def Kin (c d : signature.Selection) : Prop :=
  d = {c with system := {c.system with uses := d.system.uses}, gates := d.gates}

theorem Kin.refl (c : signature.Selection) : Kin c c := rfl

theorem Kin.trans {a b c : signature.Selection} (x : Kin a b) (y : Kin b c) : Kin a c := by
  unfold Kin at *
  rw [y,x]

variable {g : graph.Graph} {y : signature.System} {c : signature.Selection}

theorem signature_fit (h : Fit g y) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    signature.System.signature y i ⦃ x =>
      ∀ t, x = .Known t → Aimed g y.equations.val.length t ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, y.signatures.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem (h.signatures ▸ low : i.val < y.signatures.val.length)⟩
  refine returns (x := x) (by simp [signature.System.signature,fetch,deref_val,read]) ?_
  rintro t rfl
  exact h.known t (List.mem_of_getElem? read)

theorem equation_fit (h : Fit g y) {i : signature.Key} (low : i.val < y.equations.val.length) :
    signature.System.equation y i ⦃ e => y.equations.val[i.val]? = some e ∧
      e.owner.val < g.bodies.val.length ∧ e.own.val < g.patterns.val.length ∧
      ∀ r ∈ e.reads.val, r.reference.val < g.nodes.val.length ∧
        r.identity.val < g.bodies.val.length ∧ Aimed g y.equations.val.length r.target ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, y.equations.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem low⟩
  have mem := List.mem_of_getElem? read
  exact returns (x := x) (by simp [signature.System.equation,fetch,deref_val,read])
    ⟨read,(h.owners x mem).1,(h.owners x mem).2,h.reads x mem⟩

theorem usage_fit (h : Fit g y) {n : graph.Node} (low : n.val < g.nodes.val.length) :
    signature.System.usage y n ⦃ u => ∀ i, u.callee = some i → i.val < g.bodies.val.length ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, y.uses.val[n.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem (h.uses ▸ low : n.val < y.uses.val.length)⟩
  exact returns (x := x) (by simp [signature.System.usage,fetch,deref_val,read])
    (h.callees x (List.mem_of_getElem? read))

/-- One use may be replaced by any use with a stored callee. -/
theorem at_fit (h : Fit g y) {n : graph.Node} (low : n.val < g.nodes.val.length) :
    signature.System.at y n ⦃ u back => (∀ i, u.callee = some i → i.val < g.bodies.val.length) ∧
      ∀ v, (∀ i, v.callee = some i → i.val < g.bodies.val.length) →
        Fit g (back v) ∧ back v = {y with uses := (back v).uses} ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, y.uses.val[n.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem (h.uses ▸ low : n.val < y.uses.val.length)⟩
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice signature.Use)
      y.uses.slice n = .ok (y.uses.val[n.val]?,y.uses.slice.set_opt n) := RustM3.update _ _
  refine returns (x := (x,fun v => {y with uses := RustM3.write y.uses n v}))
    (by simp [signature.System.at,lift,alloc.vec.Vec.deref_mut,write,read]; rfl)
    ⟨h.callees x (List.mem_of_getElem? read),fun v good => ⟨?_,rfl⟩⟩
  refine ⟨by simpa [RustM3.write_val] using h.uses,h.signatures,h.rows,h.known,?_,h.owners,h.reads⟩
  intro u mem i eq
  rcases List.mem_or_eq_of_mem_set (by simpa [RustM3.write_val] using mem) with old | rfl
  · exact h.callees u old i eq
  · exact good i eq

theorem key_fit (h : Fit g y) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    signature.System.key y i ⦃ o => ∀ e, o = some e → e.val < y.equations.val.length ⦄ := by
  unfold signature.System.key
  step with signature_fit h low as ⟨x,known⟩
  split
  · split
    · rename_i e
      exact returns rfl (fun _ eq => by cases eq; exact known (.Equation e) rfl)
    · exact returns rfl (by simp)
  · exact returns rfl (by simp)
  · exact returns rfl (by simp)

theorem answer_good (h : Good g c) (e : signature.Key) :
    signature.Selection.answer c e ⦃ o => ∀ a, o = some a →
      a.joined.val < g.patterns.val.length ∧ a.patterns.val < g.patterns.val.length ⦄ := by
  unfold signature.Selection.answer
  simp only [deref_val,fetch,bind_ok]
  cases read : c.answers.val[e.val]? with
  | none => exact returns rfl (by simp)
  | some o => exact returns rfl (fun a eq => h.answers a (eq ▸ List.mem_of_getElem? read))

theorem contract_good (h : Good g c) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    signature.seal.Selection.contract c i ⦃ o => ∀ ps, o = some ps → ps.val < g.patterns.val.length ⦄ := by
  unfold signature.seal.Selection.contract
  step with signature_fit h.system low as ⟨x,known⟩
  split
  · split
    · step with answer_good h as ⟨o,ok⟩
      split
      · exact returns rfl (by simp)
      · rename_i a
        exact returns rfl (fun _ eq => by cases eq; exact (ok a rfl).2)
    · rename_i ps
      exact returns rfl (fun _ eq => by cases eq; exact known (.External ps) rfl)
  · exact returns rfl (by simp)
  · exact returns rfl (by simp)

theorem value_good (h : Good g c) (role : signature.Role) :
    signature.Selection.value c role ⦃ _b => True ⦄ := by
  unfold signature.Selection.value
  split
  · exact returns rfl trivial
  · exact returns rfl trivial
  · step with answer_good h as ⟨o,_⟩
    split
    · exact returns rfl trivial
    · split <;> exact returns rfl trivial

theorem items_low {ps : graph.Patterns} (low : ps.val < g.patterns.val.length) :
    graph.Graph.items g ps ⦃ xs => ∃ v, g.patterns.val[ps.val]? = some v ∧ xs.val = v.val ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, g.patterns.val[ps.val]? = some x := ⟨_,List.getElem?_eq_getElem low⟩
  unfold graph.Graph.items
  simp only [deref_val,fetch,read,bind_ok]
  exact returns rfl ⟨x,rfl,by simp⟩

theorem fetched {α : Type} (s : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i ⦃ o => o = s.val[i.val]? ⦄ :=
  returns (fetch s i) rfl

theorem emptiness {α : Type} (s : Slice α) : core.slice.Slice.is_empty s ⦃ _b => True ⦄ :=
  returns rfl trivial

theorem collecting_runs (p : graph.Pattern) : signature.shapes.collecting p ⦃ _b => True ⦄ := by
  unfold signature.shapes.collecting
  cases p.kind
  case Bind b =>
    dsimp only
    cases b.mode <;> (simp only [bind_ok]; split <;> exact returns rfl trivial)
  all_goals exact returns rfl trivial

attribute [scoped step] items_low fetched emptiness collecting_runs

theorem requires_low {ps : graph.Patterns} (low : ps.val < g.patterns.val.length) :
    signature.shapes.requires g ps ⦃ _b => True ⦄ := by
  unfold signature.shapes.requires
  step*

theorem closed_low {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    signature.equations.closed g i ⦃ _b => True ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, g.bodies.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem low⟩
  unfold signature.equations.closed
  rw [(Admit.body_iff ..).mpr read,bind_ok]
  step*

attribute [scoped step] signature_fit equation_fit usage_fit key_fit answer_good contract_good
  value_good requires_low closed_low

end RustM4.Configured.SourceChoosing
