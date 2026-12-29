import Proofs.M4.RoleBudget
import Proofs.M4.RoleTarget
import Proofs.M4.LinkStep
import Proofs.M4.Cardinality

namespace RustM4.Roles

open Aeneas.Std katlang_kernel RustM2 Ownership «structure» signature

variable {g : graph.Graph} {refs : References} {n : graph.Node} {s : signature.Selection}
variable {spell : Spell} {ps early : Option graph.Patterns} {m : Inputs} {b : Bool}

abbrev scanning (s : signature.Selection) (v : alloc.vec.Vec Use) (t : Gates) :
    signature.Selection := {s with system := {s.system with uses := v}, gates := t}

theorem Guarded.resetRecords {k} {sys : signature.System} (h : Guarded sys g refs n k)
    (v : alloc.vec.Vec Use) (r : alloc.vec.Vec (alloc.vec.Vec graph.Node)) :
    Guarded {sys with uses := v, rows := r} g refs n k := by
  induction h with
  | inserted p q => exact .inserted p q
  | link p q t u => exact .link p q ⟨t.input,t.link⟩ u
  | last p q t u x y => exact .last p q ⟨t.input,t.link⟩ u x y
  | earlier p q t u x y _ ih => exact .earlier p q ⟨t.input,t.link⟩ u x y ih

theorem Guarded.reset {k} {sys : signature.System} (h : Guarded sys g refs n k)
    (v : alloc.vec.Vec Use) : Guarded {sys with uses := v} g refs n k :=
  h.resetRecords v sys.rows

theorem Query.resetRecords (h : Query s g refs spell m n) (v : alloc.vec.Vec Use) (t : Gates)
    (r : alloc.vec.Vec (alloc.vec.Vec graph.Node)) :
    Query {s with system := {s.system with uses := v, rows := r}, gates := t} g refs spell m n := by
  unfold Query at h ⊢
  cases site : original refs n <;> simp only [site] at h
  case none => exact h
  case some =>
    obtain ⟨a,atA,info⟩ := h
    refine ⟨a,atA,?_⟩
    cases cal : callee g refs n <;> simp only [cal] at info
    case none => exact info
    case some =>
      obtain ⟨p,q,d,head,req,check,guard⟩ := info
      refine ⟨p,q,d,?_,req,check,guard⟩
      cases head with
      | absent hit => exact .absent hit
      | family hit => exact .family hit
      | external hit => exact .external hit
      | localHead a b => exact .localHead a b

theorem Query.reset (h : Query s g refs spell m n) (v : alloc.vec.Vec Use) (t : Gates) :
    Query (scanning s v t) g refs spell m n :=
  h.resetRecords v t s.system.rows

theorem location (refs : References) {i : graph.Node} (writtenAt : written refs.map n = some i) :
    scope.Scopes.site refs.scopes i = .ok (original refs n) := by
  simp [scope.Scopes.site,fetch,original,writtenAt]
  cases refs.scopes.sites.val[i.val]? <;> rfl

theorem Head.read {id}
    (h : Head s.system s.answers.val id ps early) :
    signature.seal.Selection.contract s id = .ok ps ∧
    roles.Selection.early s id = .ok early := by
  cases h with
  | absent hit | family hit | external hit =>
    simp [signature.seal.Selection.contract,roles.Selection.early,roles.Selection.peer,
      signature.System.key,signature.System.signature,fetch,hit]
  | @localHead k e hit atK =>
    have call : signature.seal.Selection.contract s id = .ok (saved s.answers.val k) := by
      simp only [signature.seal.Selection.contract,signature.System.signature,fetch,deref_val,hit,
        signature.Selection.answer,bind_ok]
      cases eq : s.answers.val[k.val]? with
      | none => simp [saved,eq]
      | some o => cases o <;> simp [saved,eq]
    refine ⟨call,?_⟩
    have same : (k ≥ s.system.earlier) ↔ s.system.earlier.val ≤ k.val := by
      simp [UScalar.le_equiv]
    simp only [roles.Selection.early,roles.Selection.peer,signature.System.key,
      signature.System.signature,fetch,deref_val,hit,bind_ok,signature.System.current]
    by_cases newer : s.system.earlier.val ≤ k.val
    · simp [same,newer,equation atK]
    · simp [same,newer,call]

theorem Requirement.read {p} (h : Requirement g (some p) b) :
    signature.shapes.requires g p = .ok b := by
  obtain ⟨v,get,rfl⟩ := h
  exact Cardinality.requires g p v get

end RustM4.Roles
