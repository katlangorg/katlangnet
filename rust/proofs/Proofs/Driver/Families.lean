import Proofs.Driver.SignatureFacts
import Proofs.Driver.OpenSlots

/-! The baseline for both arity checks is exactly the first undamaged arm. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar parser signatures

variable {a : Point}

variable {i : Nat}

variable {arms more : List Syntax.Arm} {head : Syntax.Head} {body : Syntax.Scope} {idx : Usize}
  {ref : Option Usize}

def intact (a : Syntax.Arm) := !(Grammar.armHead a).recovered

def baseAt (arms : List Syntax.Arm) := arms.findIdx intact

def baseArm (arms : List Syntax.Arm) := arms[baseAt arms]?

def Reference (arms : List Syntax.Arm) : Option Usize → Prop
  | none => baseAt arms = arms.length
  | some i => baseAt arms = i.val ∧ i.val < arms.length

theorem Reference.noneHere (h : Reference arms none) : baseArm arms = none := by
  change baseAt arms = arms.length at h
  simp [baseArm,h]

theorem Reference.onlyErrors (h : Reference arms none) :
    ∀ a ∈ arms, (Grammar.armHead a).recovered = true := by
  change arms.findIdx intact = arms.length at h
  simpa [intact] using List.findIdx_eq_length.mp h

theorem Reference.kept (h : Reference arms (some idx)) (more : List Syntax.Arm) :
    Reference (arms++more) (some idx) ∧ baseArm (arms++more) = baseArm arms := by
  obtain ⟨eq,lt⟩ := h
  have inside : baseAt arms < arms.length := by omega
  have new : baseAt (arms++more) = baseAt arms := by
    unfold baseAt at inside ⊢
    rw [List.findIdx_append,ite_eq_left inside]
  unfold baseArm
  rw [new,List.getElem?_append_left inside]
  exact ⟨⟨new.trans eq,by simp;omega⟩,rfl⟩

theorem Reference.bad (h : Reference arms ref) (bad : head.recovered = true) :
    Reference (arms++[.mk head body]) ref ∧ baseArm (arms++[.mk head body]) = baseArm arms := by
  cases ref with
  | some idx => exact h.kept _
  | none =>
    have new : Reference (arms++[.mk head body]) none := by
      apply List.findIdx_eq_length.mpr
      intro a mem
      rcases List.mem_append.mp mem with prior | last
      · simp [intact,h.onlyErrors _ prior]
      simp only [List.mem_singleton] at last
      simp [intact,last,Grammar.armHead,bad]
    exact ⟨new,new.noneHere.trans h.noneHere.symm⟩

theorem Reference.first (h : Reference arms none) (good : head.recovered = false)
    (position : idx.val = arms.length) :
    Reference (arms++[.mk head body]) (some idx) ∧
      baseArm (arms++[.mk head body]) = some (.mk head body) := by
  have eq : baseAt (arms++[.mk head body]) = arms.length := by
    change arms.findIdx intact = arms.length at h
    simp [baseAt,List.findIdx_append,h,List.findIdx_cons,intact,Grammar.armHead,good]
  refine ⟨⟨eq.trans position.symm,by simp [position]⟩,?_⟩
  simp [baseArm,eq]

end

/-! A catch-all is established only once and only by an intact nonduplicate of the baseline arity. -/

section

open diagnostics lexer reader Grammar parser signatures

variable {a : Point}

variable {ps : List Pat}

variable {s : Source} {arms more : List Syntax.Arm} {head : Syntax.Head} {body : Syntax.Scope}
  {idx : Usize} {ref : Option Usize} {b : Syntax.Arm} {n : Nat}

def covering (s : Source) (arms : List Syntax.Arm) : Option Syntax.Arm :=
  (baseArm arms).bind fun first => firstCover s (Grammar.armHead first).parameters.length [] arms

def qualifies (s : Source) (n : Nat) (prior : List Syntax.Arm) (head : Syntax.Head) :=
  !head.recovered && head.parameters.length == n &&
    !presentIn s head.parameters prior && catchAll s head.parameters

theorem lastCover (s : Source) (n : Nat) (prior arms : List Syntax.Arm)
    (head : Syntax.Head) (body : Syntax.Scope) :
    firstCover s n prior (arms++[.mk head body]) =
      (firstCover s n prior arms).or
        (if qualifies s n (prior++arms) head then some (.mk head body) else none) := by
  induction arms generalizing prior with
  | nil => simp [firstCover,qualifies,Grammar.armHead]
  | cons a xs ih =>
    rw [List.cons_append,firstCover,firstCover]
    split
    · rfl
    simp [ih,List.append_assoc]

theorem Reference.noIntact (h : Reference arms none) (s : Source) (n : Nat) :
    firstCover s n more arms = none := by
  have all := h.onlyErrors
  clear h
  induction arms generalizing more with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (fun b mem => all b (List.mem_cons_of_mem _ mem)) (more := more++[a])
    simp [firstCover,all a (by simp),tail]

theorem Reference.newClass (h : Reference arms none) (s : Source) (ps : List Pat) :
    presentIn s ps arms = false := by
  simp [presentIn,List.any_eq_false]
  intro a mem
  simp [h.onlyErrors a mem]

theorem coverBad (s : Source) (h : Reference arms ref) (bad : head.recovered = true) :
    covering s (arms++[.mk head body]) = covering s arms := by
  unfold covering
  rw [(h.bad (body := body) bad).2]
  cases baseArm arms with
  | none => rfl
  | some a => simp [lastCover,qualifies,bad]

theorem coverFirst (s : Source) (h : Reference arms none)
    (good : head.recovered = false) (pos : idx.val = arms.length) :
    covering s (arms++[.mk head body]) =
      if catchAll s head.parameters then some (.mk head body) else none := by
  unfold covering
  rw [(h.first (body := body) good pos).2]
  simp [lastCover,qualifies,good,h.noIntact,h.newClass,Grammar.armHead]

theorem coverMore (s : Source) (h : Reference arms (some idx))
    (base : baseArm arms = some b) :
    covering s (arms++[.mk head body]) =
      (covering s arms).or
        (if qualifies s (Grammar.armHead b).parameters.length arms head then some (.mk head body) else none) := by
  unfold covering
  rw [(h.kept _).2,base]
  simp [lastCover]

end

/-! The facts accompanying every stored branch belong to its own declaration. -/

section

open diagnostics lexer reader Grammar parser signatures

variable {r : Mask} {t u : raw.Tree}

variable {i : Nat}

variable {s : Source} {arms : List Syntax.Arm} {head : Syntax.Head} {body : Syntax.Scope}
  {b : Syntax.Arm} {n : Nat} {fs : List Facts} {cs : List raw.Clause} {f : Facts}
  {c : raw.Clause} {mask : Mask}

structure Field (s : Source) (r : Mask) (t : raw.Tree) (c : raw.Clause) (f : Facts)
    (b : Syntax.Arm) : Prop where
  header : Grammar.armHead b = Storage.armHead c (Grammar.armHead b).parameters
  parameters : Saved r t (.level c.parameters) (.patterns (Grammar.armHead b).parameters)
  contents : Saved r t (.body c.body) (.scope (Grammar.armBody b))
  summary : ∃ k, CheckedFacts s (Grammar.armHead b).parameters f k ((Grammar.armHead b).recovered = false)

theorem Field.read (h : Field s r t c f b) : Saved r t (.clause c) (.arm b) := by
  obtain ⟨header,level,scope,_⟩ := h
  obtain ⟨head,body⟩ := b
  change head = Storage.armHead c head.parameters at header
  intro u hold
  exact header.symm ▸ (Reads.clause (level hold) (scope hold))

theorem Field.weaken (h : Field s r t c f b) (hold : Holds t r u)
    (safe : Preserves r t mask) : Field s mask u c f b :=
  ⟨h.header,h.parameters.weaken hold safe,h.contents.weaken hold safe,h.summary⟩

inductive Fields (s : Source) (r : Mask) (t : raw.Tree) :
    List raw.Clause → List Facts → List Syntax.Arm → Prop where
  | nil : Fields s r t [] [] []
  | cons {c : raw.Clause} {cs : List raw.Clause} {f : Facts} {fs : List Facts} {b : Syntax.Arm} {arms : List Syntax.Arm} : Field s r t c f b → Fields s r t cs fs arms →
      Fields s r t (c::cs) (f::fs) (b::arms)

theorem Fields.read (h : Fields s r t cs fs arms) :
    Saved r t (.branches cs) (.branches arms) := by
  induction h with
  | nil => exact fun _ _ => .branches_nil
  | cons hd _ ih => exact fun _ hold => .branches_cons (hd.read hold) (ih hold)

theorem Fields.length (h : Fields s r t cs fs arms) :
    cs.length = arms.length ∧ fs.length = arms.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp [ih.1,ih.2]

theorem Fields.nth (h : Fields s r t cs fs arms) (get : arms[n]? = some b) :
    ∃ c f, cs[n]? = some c ∧ fs[n]? = some f ∧ Field s r t c f b := by
  induction h generalizing n with
  | nil => simp at get
  | cons hd _ ih =>
    cases n with
    | zero => simp at get;subst b;exact ⟨_,_,rfl,rfl,hd⟩
    | succ i => exact ih (n := i) get

theorem Fields.more (h : Fields s r t cs fs arms) (new : Field s r t c f b) :
    Fields s r t (cs++[c]) (fs++[f]) (arms++[b]) := by
  induction h with
  | nil => exact .cons new .nil
  | cons head _ ih => exact .cons head ih

theorem Fields.weaken (h : Fields s r t cs fs arms) (hold : Holds t r u)
    (safe : Preserves r t mask) : Fields s mask u cs fs arms := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons (head.weaken hold safe) ih

end

/-! A live family preserves the first marker, matching branches, reference head, and catch-all. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {r : Mask} {t u : raw.Tree} {a : Point}

variable {s : Source} {arms : List Syntax.Arm} {idx : Usize} {b : Syntax.Arm} {cs : raw.Clauses}
  {f : Family} {mask : Mask} {tag : Bool} {m q : Parser} {g : Group}
  {prev : Option (raw.Patterns × Usize)}

inductive Covers (s : Source) (r : Mask) (t : raw.Tree) :
    Option Syntax.Arm → Option (raw.Patterns × Usize) → Prop where
  | none : Covers s r t none none
  | some {a id} {line : Usize} :
    Saved r t (.level id) (.patterns (Grammar.armHead a).parameters) →
    line.val = lineOf s (Grammar.armHead a).nameSpan → Covers s r t (some a) (some (id,line))

theorem Covers.weaken {a} (h : Covers s r t a prev) (hold : Holds t r u)
    (safe : Preserves r t mask) : Covers s mask u a prev := by
  cases h with
  | none => exact .none
  | some saved line => exact .some (saved.weaken hold safe) line

def tagAt (arms : List Syntax.Arm) := arms.findSome? (fun a => (Grammar.armHead a).marked)

structure Assembled (s : Source) (r : Mask) (t : raw.Tree) (cs : raw.Clauses)
    (f : Family) (arms : List Syntax.Arm) (tag : Bool) : Prop where
  written : cs.public = tag
  kind : cs.grouping = .Conditional
  marker : cs.marker = tagAt arms
  stored : Fields s r t cs.branches.val f.facts.val arms
  keys : ArmKeys s f.keys arms
  reference : Reference arms f.reference
  leader : Covers s r t (covering s arms) f.catch

theorem Assembled.weaken (h : Assembled s r t cs f arms tag) (hold : Holds t r u)
    (safe : Preserves r t mask) : Assembled s mask u cs f arms tag :=
  ⟨h.written,h.kind,h.marker,h.stored.weaken hold safe,h.keys,h.reference,h.leader.weaken hold safe⟩

/-- An active family has matching entries in the raw arena and the
parser's private analysis table at the same index. -/
def Assembly (s : Source) (r : Mask) (m : Parser) (idx : raw.Group) (arms : List Syntax.Arm)
    (tag : Bool) : Prop :=
  ∃ cs f, m.tree.groups.val[idx.val]? = some cs ∧
    m.declarations.families.val[idx.val]? = some f ∧ Assembled s r m.tree cs f arms tag

abbrev Joined (s : Source) (r : Mask) (m : Parser) (idx : raw.Group) (g : Group) :=
  Assembly s r m idx g.arms (Grammar.armHead g.first).isPublic

theorem Assembly.grow (h : Assembly s r m idx arms tag)
    (big : Base m q) (safe : Preserves r m.tree mask) : Assembly s mask q idx arms tag := by
  obtain ⟨cs,f,rawAt,details,h⟩ := h
  exact ⟨_,_,big.groups rawAt,big.families details,h.weaken (supports big.toExtends _) safe⟩

theorem tagMore (arms : List Syntax.Arm) (b : Syntax.Arm) :
    tagAt (arms++[b]) = (tagAt arms).or (Grammar.armHead b).marked := by
  unfold tagAt
  induction arms with
  | nil => simp
  | cons a xs ih =>
    rw [List.cons_append,List.findSome?_cons,List.findSome?_cons]
    cases (Grammar.armHead a).marked <;> simp [ih]

end

end RustM3.Driver
