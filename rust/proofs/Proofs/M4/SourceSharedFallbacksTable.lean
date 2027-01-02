import Proofs.M4.RootReturns

/-! A dot leads to the plain name below its fallback. Three kinds of
expressions decide how many dots lead to one name: a dot with its receiver
and its fallback, a Grace mark with its operand, and everything else. A
table of expressions is read here as a list of such cells.

One choice of an origin for every name describes the receivers of all its
dots. A copy of a dot counts as the same receiver as the dot itself, so the
copies that a group or a corrected open target makes agree with the choice.
The origin of a receiver is always older than the name after it. -/

namespace RustM4.Configured.SourceSharedFallbacks

open Aeneas.Std katlang_kernel

/-- What matters of one stored expression. -/
inductive Cell where
  | dot (receiver fallback : Nat)
  | grace (inner : Nat)
  | other

/-- The plain name at a place or below the Grace mark there. -/
def bare (c : List Cell) (n : Nat) : Nat :=
  match c[n]? with
  | some (.grace i) => i
  | _ => n

/-- What a receiver is. A dot counts as the name that it leads to. -/
def origin (c : List Cell) (n : Nat) : Bool × Nat :=
  match c[n]? with
  | some (.dot _ f) => (true,bare c f)
  | _ => (false,bare c n)

/-- A dot has the receiver that is chosen for its name. A Grace mark stands
directly above something that is neither a mark nor a dot. -/
def Sound (K : Nat → Bool × Nat) (c : List Cell) : Cell → Prop
  | .dot r f => r < c.length ∧ f < c.length ∧ origin c r = K (bare c f)
  | .grace i => c[i]? = some .other
  | .other => True

/-- One choice fits every dot of the table. The origin of a receiver is older
than the name after it. -/
structure Fine (K : Nat → Bool × Nat) (c : List Cell) : Prop where
  each : ∀ x ∈ c, Sound K c x
  down : ∀ k j, K k = (true,j) → j < k

variable {K L : Nat → Bool × Nat} {c d t : List Cell} {x : Cell} {n r : Nat}

/-! ## Growing tables -/

private theorem Fine.low (h : Fine K c) (low : n < c.length) : bare c n < c.length := by
  unfold bare
  split
  · next i read =>
    have inner : c[i]? = some .other := h.each _ (List.mem_of_getElem? read)
    exact (List.getElem?_eq_some_iff.mp inner).choose
  exact low

theorem bare_append (low : n < c.length) : bare (c ++ t) n = bare c n := by
  unfold bare
  rw [List.getElem?_append_left low]

theorem Fine.origin_append (h : Fine K c) (low : n < c.length) :
    origin (c ++ t) n = origin c n := by
  unfold origin
  rw [List.getElem?_append_left low,bare_append low]
  cases read : c[n]? with
  | none => rfl
  | some x =>
    cases x with
    | dot m f =>
      have dot : Sound K c (.dot m f) := h.each _ (List.mem_of_getElem? read)
      exact congrArg (Prod.mk true) (bare_append dot.2.1)
    | grace | other => rfl

/-- New expressions disturb nothing that is stored or still to be stored. -/
theorem Fine.later (h : Fine K c) (ok : Sound K c x) : Sound K (c ++ t) x := by
  cases x with
  | dot m f =>
    obtain ⟨one,two,same⟩ := ok
    have size : (c ++ t).length = c.length+t.length := List.length_append
    exact ⟨by omega,by omega,by rw [h.origin_append one,bare_append two,same]⟩
  | grace i => exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp ok).choose).trans ok
  | other => trivial

theorem Fine.add (h : Fine K c) (new : ∀ x ∈ t, Sound K (c ++ t) x) : Fine K (c ++ t) where
  each x mem := (List.mem_append.mp mem).elim (fun old => h.later (h.each x old)) (new x)
  down := h.down

/-- The choice for a name that is not stored yet is free. -/
private theorem Fine.agree (h : Fine K c) (same : ∀ n < c.length, L n = K n)
    (ok : Sound K c x) : Sound L c x := by
  cases x with
  | dot m f => exact ⟨ok.1,ok.2.1,ok.2.2.trans (same _ (h.low ok.2.1)).symm⟩
  | grace | other => exact ok

/-! ## Names -/

/-- A name is stored alone or below one Grace mark. -/
def Naming (c t : List Cell) : Prop := t = [.other] ∨ t = [.other,.grace c.length]

theorem Naming.sound (new : Naming c t) : ∀ x ∈ t, Sound K (c ++ t) x := by
  rcases new with rfl | rfl <;> simp [Sound]

/-- The dot of a new name may have any receiver. -/
theorem Fine.name (h : Fine K c) (new : Naming c t) (r : Nat) :
    ∃ L, Fine L (c ++ t) ∧ (∀ x, Sound K c x → Sound L (c ++ t) x) ∧
      L c.length = origin (c ++ t) r := by
  have old : ∀ n < c.length, (if n = c.length then origin (c ++ t) r else K n) = K n :=
    fun n low => ite_eq_right (Nat.ne_of_lt low)
  have down : ∀ j, origin (c ++ t) r = (true,j) → j < c.length := by
    intro j eq
    by_cases low : r < c.length
    · rw [h.origin_append low] at eq
      unfold origin at eq
      split at eq
      · next m f read =>
        have dot : Sound K c (.dot m f) := h.each _ (List.mem_of_getElem? read)
        exact (Prod.mk.inj eq).2 ▸ h.low dot.2.1
      cases eq
    unfold origin at eq
    rw [List.getElem?_append_right (Nat.le_of_not_lt low)] at eq
    split at eq
    · next m f read =>
      have mem := List.mem_of_getElem? read
      rcases new with rfl | rfl <;> simp at mem
    cases eq
  have fine : Fine (fun n => if n = c.length then origin (c ++ t) r else K n) c := by
    refine ⟨fun x mem => h.agree old (h.each x mem),fun k j eq => ?_⟩
    split at eq
    · next last => exact last ▸ down j eq
    exact h.down k j eq
  exact ⟨_,fine.add new.sound,fun x ok => fine.later (h.agree old ok),ite_eq_left rfl⟩

/-! ## Joined tables -/

/-- A cell of a document that is stored after `n` other expressions. -/
def shift (n : Nat) : Cell → Cell
  | .dot r f => .dot (n+r) (n+f)
  | .grace i => .grace (n+i)
  | .other => .other

private theorem read_shifted :
    (c ++ d.map (shift c.length))[c.length+n]? = (d[n]?).map (shift c.length) := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_map]

private theorem bare_shifted :
    bare (c ++ d.map (shift c.length)) (c.length+n) = c.length+bare d n := by
  unfold bare
  rw [read_shifted]
  cases d[n]? with
  | none => rfl
  | some x => cases x <;> rfl

private theorem origin_shifted : origin (c ++ d.map (shift c.length)) (c.length+n) =
    ((origin d n).1,c.length+(origin d n).2) := by
  unfold origin
  rw [read_shifted,bare_shifted]
  cases d[n]? with
  | none => rfl
  | some x =>
    cases x with
    | dot m f => exact congrArg (Prod.mk true) bare_shifted
    | grace | other => rfl

/-- Two documents share no name, so their choices can be joined. -/
theorem Fine.join (h : Fine K c) (g : Fine L d) :
    ∃ M, Fine M (c ++ d.map (shift c.length)) := by
  let M : Nat → Bool × Nat := fun k =>
    if k < c.length then K k else ((L (k-c.length)).1,c.length+(L (k-c.length)).2)
  have old : ∀ n < c.length, M n = K n := fun n low => ite_eq_left low
  have new : ∀ n, M (c.length+n) = ((L n).1,c.length+(L n).2) := by simp [M]
  have fine : Fine M c := by
    refine ⟨fun x mem => h.agree old (h.each x mem),fun k j eq => ?_⟩
    by_cases low : k < c.length
    · exact h.down k j ((old k low).symm.trans eq)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
    rw [new] at eq
    obtain ⟨dot,rfl⟩ := Prod.mk.inj eq
    have : (L n).2 < n := g.down n _ (Prod.ext dot rfl)
    omega
  refine ⟨M,fine.add fun x mem => ?_⟩
  obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
  have ok := g.each y hit
  have size : (c ++ d.map (shift c.length)).length = c.length+d.length := by simp
  cases y with
  | dot m f =>
    obtain ⟨one,two,same⟩ := ok
    exact ⟨by omega,by omega,by rw [origin_shifted,bare_shifted,new,same]⟩
  | grace i =>
    change (c ++ _)[c.length+i]? = some .other
    rw [read_shifted,show d[i]? = some .other from ok]
    rfl
  | other => trivial

end RustM4.Configured.SourceSharedFallbacks
