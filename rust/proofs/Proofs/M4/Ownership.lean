import Relations.M4.Ownership

/-! Terminating selection against the pinned owner judgment. Assumptions
about index construction are explicit. No assumption about the return,
success or termination of the owner walk is needed. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def Search {α : Type} (t : scope.Index α) : Prop :=
  ∀ i j answer, Exact t i j answer → scope.Index.get t i j = .ok answer

structure Searchable (s : scope.Scopes) : Prop where
  written : Search s.captures
  inferred : Search s.inferred
  property : Search s.properties

variable {s : scope.Scopes} {n : graph.Name} {word : KatLang.Ident} {mode : scope.Chain}
  {r : Row}

theorem retrieve (h : Represents s n word mode r) :
    scope.Scopes.level s r.id = .ok r.data := by
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope.Level)
      (alloc.vec.Vec.deref s.levels) r.id = .ok (some r.data) := by
    change Result.ok (alloc.vec.Vec.deref s.levels).val[r.id.val]? = _
    have d : (alloc.vec.Vec.deref s.levels).val = s.levels.val := Slice.from_val _ _
    rw [d, h.read]
  simp [scope.Scopes.level, read]

theorem lookup (valid : Searchable s) (h : Represents s n word mode r) :
    scope.Scopes.binding s r.id n = .ok (r.formal.or r.inferred) := by
  simp only [scope.Scopes.binding, retrieve h, bind_ok, valid.written _ _ _ h.declared,
    valid.inferred _ _ _ h.promoted]
  cases r.formal <;> cases r.inferred <;> rfl

theorem level (valid : Searchable s) (h : Represents s n word mode r) :
    scope.Scopes.here s r.id n mode = scope.choose (parameter mode r) r.member := by
  have mem : scope.Scopes.member s r.id n = .ok r.member := by
    simp only [scope.Scopes.member, valid.property _ _ _ h.bound, bind_ok]
    cases r.member <;> rfl
  have param := lookup valid h
  have lev := retrieve h
  cases mode
  · simp [scope.Scopes.here, param, mem, parameter]
  cases eq : r.data.ingress with
  | none => simp [scope.Scopes.here, eq, lev, mem, parameter, param]
  | some ingress =>
    cases ingress <;> simp [scope.Scopes.here, eq, lev, mem, parameter, param]

theorem deciding (p : scope.Binding) (m : Option graph.Member) :
    scope.choose (some p) m = .ok (some (.Parameter p)) := by rfl

private theorem past (rs : List KatLang.OwnerLevel) (offset : Nat) (w : KatLang.Ident) :
    match KatLang.selectOwnedDeclarationFrom offset rs w with
    | .none => True
    | .parameter j | .property j => offset ≤ j := by
  induction rs generalizing offset with
  | nil => trivial
  | cons r rs ih =>
    rw [KatLang.selectOwnedDeclarationFrom]
    by_cases p : r.parameters.contains w = true
    · rw [ite_eq_left p]
    by_cases q : r.properties.contains w = true
    · rw [ite_eq_right p, ite_eq_left q]
    simp only [p,q]
    specialize ih (offset+1)
    cases eq : KatLang.selectOwnedDeclarationFrom (offset+1) rs w <;>
      rw [eq] at ih <;> simp at ih ⊢ <;> omega

private theorem shift (rs : List Row) (offset : Nat) (w : KatLang.Ident)
    (mode : scope.Chain) (r : Row) :
    let k := KatLang.selectOwnedDeclarationFrom (offset+1) (rs.map Row.core) w
    project (r::rs) mode offset k = project rs mode (offset+1) k := by
  have h := past (rs.map Row.core) (offset+1) w
  dsimp only
  cases eq : KatLang.selectOwnedDeclarationFrom (offset+1) (rs.map Row.core) w with
  | none => rfl
  | parameter j | property j =>
    rw [eq] at h
    change offset + 1 ≤ j at h
    have d : j - offset = (j - (offset+1)) + 1 := by omega
    simp only [project, d, List.getElem?_cons_succ]

theorem walk (valid : Searchable s) {current : Option graph.Instance} {rs : List Row}
    (chain : Chain s n word mode current rs) (i : Nat) :
    scope.Scopes.select_loop current s n mode = .ok (project rs mode i
      (KatLang.selectOwnedDeclarationFrom i (rs.map Row.core) word)) := by
  induction chain generalizing i with
  | endOf =>
    rw [scope.Scopes.select_loop]
    rfl
  | @cons r rs represented _ ih =>
    rw [scope.Scopes.select_loop, List.map_cons, KatLang.selectOwnedDeclarationFrom]
    simp only [level valid represented, represented.param, represented.prop]
    cases p : parameter mode r with
    | some b =>
      simp [scope.choose, project, p]
    | none =>
      cases m : r.member with
      | some a => simp [scope.choose, project, m]
      | none =>
        simp only [scope.choose, bind_ok, retrieve represented, ih (i+1)]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact congrArg Result.ok (shift rs i word mode r).symm

theorem direct (valid : Searchable s) {start : graph.Instance} {rs : List Row}
    (chain : Chain s n word mode (some start) rs) :
    scope.Scopes.select s start n mode = .ok (judgment rs mode word) :=
  walk valid chain 0

theorem direct_iff (valid : Searchable s) {start : graph.Instance} {rs : List Row}
    (chain : Chain s n word mode (some start) rs) (answer : Option scope.Declaration) :
    scope.Scopes.select s start n mode = .ok answer ↔ judgment rs mode word = answer := by
  rw [direct valid chain]
  exact ⟨fun h => Result.ok_injective h, congrArg Result.ok⟩

end RustM4.Ownership
