import Proofs.Driver.AssignmentTargets

/-! Repeated collecting targets are reset without changing the written extent. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.assignments

section

variable {b : Syntax.Arm}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {bs : List raw.Binding}

variable {seen : Bool} {last : raw.Binding}

def targetCount (bs : List raw.Binding) := (bs.map assignmentPat).countP matchesCollect

def targetFirst (bs : List raw.Binding) : Option source.Span := do
  let some (.bind id (.collect star)) := (bs.map assignmentPat).find? matchesCollect | none
  some (across star id)

/-- Repair changes repeated collecting roles to fixed roles.
The leftmost target and the spans of every name survive. -/
def fixBindings : Bool → List raw.Binding → List raw.Binding
  | _, [] => []
  | seen, b::bs =>
    let mark := matchesCollect (assignmentPat b)
    (if seen && mark then {b with binder := .Fixed} else b) ::
      fixBindings (seen || mark) bs

theorem fixedTargets (bs : List raw.Binding) (seen : Bool) :
    (fixBindings seen bs).map assignmentPat = repair false seen (bs.map assignmentPat) := by
  induction bs generalizing seen with
  | nil => rfl
  | cons b bs ih =>
    rw [fixBindings,List.map_cons,List.map_cons,repair,ih]
    obtain ⟨id,binder⟩ := b
    cases binder <;> cases seen <;>
      simp [repairedItem,assignmentPat,Storage.binding,matchesCollect]

theorem fixedNames (bs : List raw.Binding) (seen : Bool) :
    (fixBindings seen bs).map raw.Binding.name = bs.map raw.Binding.name := by
  induction bs generalizing seen with
  | nil => rfl
  | cons b bs ih =>
    rw [fixBindings,List.map_cons,List.map_cons,ih]
    split <;> rfl

theorem coverAfter (bs : List raw.Binding) :
    targetCover ((fixBindings false bs).map assignmentPat) = targetCover (bs.map assignmentPat) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    let last := (b::bs).getLast (by simp)
    let other := (fixBindings false (b::bs)).getLast (by simp [fixBindings])
    have full : (b::bs).getLast? = some last := rfl
    have after : (fixBindings false (b::bs)).getLast? = some other := rfl
    have eq : other.name = last.name := by
      have step := congrArg List.getLast? (fixedNames (b::bs) false)
      rwa [List.getLast?_map,List.getLast?_map,full,after,Option.map_some,Option.map_some,
        Option.some.injEq] at step
    unfold targetCover
    rw [List.getLast?_map,List.getLast?_map,full,after]
    simp [assignmentPat,fixBindings,eq]

theorem targetExcess (bs : List raw.Binding) :
    excess (bs.map assignmentPat) = decide (1 < targetCount bs) := by
  have none : restLevels (bs.map assignmentPat) = [] := by
    induction bs <;> simp [restLevels,assignmentPat,sublevels, *]
  rw [excessive,none,List.any_cons,List.any_nil,Bool.or_false]
  rfl

end

/-! The first collecting marker determines the surviving span and the excess report. -/

section

variable {b : Syntax.Arm}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {bs : List raw.Binding}

variable {found : Option source.Span} {bad : Bool}

def collectorHere (b : raw.Binding) : Option source.Span :=
  match b.binder with
  | .Collect star => some (across star b.name)
  | _ => none

def markerAfter (first : Option source.Span) (bs : List raw.Binding) :=
  first.or (targetFirst bs)

def moreThanOne (found : Option source.Span) (bad : Bool) (bs : List raw.Binding) :=
  bad || decide (1 < found.isSome.toNat + targetCount bs)

theorem markerNext (found : Option source.Span) (b : raw.Binding) (bs : List raw.Binding) :
    markerAfter found (b::bs) = markerAfter (found.or (collectorHere b)) bs := by
  obtain ⟨id,binder⟩ := b
  cases binder <;> cases found <;>
    simp [markerAfter,collectorHere,targetFirst,assignmentPat,Storage.binding,List.find?_cons,
      matchesCollect]

theorem overNext (found : Option source.Span) (bad : Bool) (b : raw.Binding) (bs : List raw.Binding) :
    moreThanOne found bad (b::bs) =
      moreThanOne (found.or (collectorHere b)) (bad || (found.isSome && (collectorHere b).isSome)) bs := by
  obtain ⟨id,binder⟩ := b
  cases binder <;> cases found <;> cases bad <;>
    simp [moreThanOne,collectorHere,targetCount,assignmentPat,Storage.binding,matchesCollect,
      List.countP_cons]

theorem hasMarker (bs : List raw.Binding) :
    (bs.map assignmentPat).any matchesCollect = (targetFirst bs).isSome := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨id,binder⟩ := b
    cases binder <;>
      simp [targetFirst,assignmentPat,Storage.binding,List.find?_cons,matchesCollect] at ih ⊢ <;>
      exact ih

theorem hasAfter (bs : List raw.Binding) :
    ((fixBindings false bs).map assignmentPat).any matchesCollect = (targetFirst bs).isSome := by
  rw [←hasMarker]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨id,binder⟩ := b
    cases binder <;> simp [fixBindings,assignmentPat,Storage.binding,matchesCollect] at ih ⊢ <;> exact ih

theorem foundAt (many : excess (bs.map assignmentPat) = true) :
    ∃ id star, (bs.map assignmentPat).find? matchesCollect = some (.bind id (.collect star)) ∧
      targetFirst bs = some (across star id) := by
  rw [targetExcess,decide_eq_true_iff] at many
  have pos : 0 < targetCount bs := by omega
  clear many
  induction bs with
  | nil => simp [targetCount] at pos
  | cons b bs ih =>
    rw [targetCount,List.map_cons,List.countP_cons] at pos
    obtain ⟨id,binder⟩ := b
    cases binder with
    | Collect mark => exact ⟨id,mark,rfl,rfl⟩
    | Fixed | Meta =>
      obtain ⟨id,mark,get,kept⟩ := ih (by
        simpa [targetCount,assignmentPat,Storage.binding,matchesCollect] using pos)
      exact ⟨id,mark,get,kept⟩

end

/-! The recovered target level preserves all other levels. -/

section

variable {t u : raw.Tree}

variable {x : Pat}

variable {more : List Group} {names : ByName} {b : Syntax.Arm} {y : Parser}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {bs : List raw.Binding} {a' : raw.Binding} {k : raw.Patterns}

variable {n count : Usize} {prior : List raw.Binding} {found : Option source.Span}
  {bad seen : Bool}

def correctTarget (seen : Bool) (b : raw.Binding) :=
  if seen && matchesCollect (assignmentPat b) then {b with binder := raw.Binder.Fixed} else b

theorem fixStep (h : NamesAt t k (prior++a'::bs)) (pos : n.val = prior.length)
    (lt : n.val < count.val) (found : Option source.Span) (bad : Bool) :
    ∃ u, Patch t k u ∧ NamesAt u k (prior++correctTarget found.isSome a'::bs) ∧
      Parser.recover_targets_loop t k count found bad n =
        Parser.recover_targets_loop u k count (found.or (collectorHere a'))
          (bad || (found.isSome && (collectorHere a').isSome)) (Layout.inc n) := by
  have item := h.read (n := n) (a' := a') (by simp [pos])
  rw [Parser.recover_targets_loop,ite_eq_left (show n < count from lt),item]
  obtain ⟨id,binder⟩ := a'
  cases binder with
  | Meta | Fixed =>
    refine ⟨t,Patch.refl _ _,?_,?_⟩
    · simpa [correctTarget,assignmentPat,Storage.binding,matchesCollect] using h
    cases found <;> simp [collectorHere,Layout.inc,lift]
  | Collect mark =>
    cases found with
    | none =>
      exact ⟨t,Patch.refl _ _,h,by
        simp [collectorHere,reader.through,across,core.option.Option.is_some,Layout.inc,lift]⟩
    | some seen =>
      obtain ⟨u,put,patch,after⟩ := h.rebind pos ⟨id,.Fixed⟩
      exact ⟨u,patch,after,by simp [put,collectorHere,core.option.Option.is_some,Layout.inc,lift]⟩

theorem correctTargets (h : NamesAt t k (prior++bs)) (pos : n.val = prior.length)
    (len : count.val = prior.length + bs.length) (found : Option source.Span) (bad : Bool) :
    ∃ u, Parser.recover_targets_loop t k count found bad n =
      .ok (u,markerAfter found bs,moreThanOne found bad bs) ∧
      Patch t k u ∧ NamesAt u k (prior++fixBindings found.isSome bs) := by
  induction bs generalizing prior n t found bad with
  | nil =>
    have done : ¬n < count := by simp at len; rw [UScalar.lt_equiv];omega
    refine ⟨t,?_,Patch.refl _ _,h⟩
    rw [Parser.recover_targets_loop,ite_eq_right done]
    cases found <;> simp [markerAfter,targetFirst,moreThanOne,targetCount]
  | cons b bs ih =>
    rw [List.length_cons] at len
    have lt : n.val < count.val := by omega
    obtain ⟨u,patch,names,run⟩ := fixStep h pos lt found bad
    let x := correctTarget found.isSome b
    have inc := Layout.inc_val n (lt.trans_le (by
      simp only [Usize.max,Usize.numBits];exact Nat.le_sub_one_of_lt count.hBounds))
    obtain ⟨y,step,more,after⟩ := ih (prior := prior++[x]) (n := Layout.inc n)
      (by simpa [x] using names) (by simp;omega) (by simp;omega)
      (found.or (collectorHere b)) (bad || (found.isSome && (collectorHere b).isSome))
    refine ⟨y,by rw [run,markerNext,overNext,step],patch.thenPatch more,?_⟩
    have eq : (found.or (collectorHere b)).isSome =
        (found.isSome || matchesCollect (assignmentPat b)) := by
      obtain ⟨id,binder⟩ := b
      cases found <;> cases binder <;> rfl
    rw [eq,List.append_assoc,List.singleton_append] at after
    exact after

end

/-! The repaired pattern list becomes immutable before publication. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point}

variable {ps : List Pat} {x : Pat} {i j : Nat}

variable {m q : Parser}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {bs : List raw.Binding} {k : raw.Patterns}

theorem Patch.keepLevel (patch : Patch t k u) (active : r (.patterns k)) : Holds t r u := by
  rw [patch.form]
  refine ⟨fun _ _ h => h,fun _ _ h _ => h,fun _ _ h _ => h,fun _ _ h _ => h,?_,fun _ _ h _ => h⟩
  intro i x get free
  exact patch.away get (by intro eq;cases eq;exact free active)

theorem Patch.finishLevel (patch : Patch m.tree k u)
    (live : Live w (protect r (.patterns k)) p m) :
    Live w r p {m with tree := u} ∧ Apart (.patterns k) m {m with tree := u} ∧
      bill {m with tree := u} p = bill m p := by
  refine ⟨live.transport (patch.keepLevel (.inr rfl)) (fun _ _ h => .inl h)
    (by rw [patch.form]) ?_,⟨patch.keepLevel rfl,fun _ _ h => h,fun _ _ h => h⟩,?_⟩
  · intro j active
    have := live.ownedSlots j (.inl active)
    rw [patch.form]
    cases j <;> first | exact this | simp only [existsAt,patch.height];exact this
  rw [patch.form]
  simp only [bill,patch.height]

def correctAssignment (ps : List Pat) : Judgement Unit := do
  if excess ps then
    let some (.bind id (.collect marker)) := ps.find? matchesCollect | .excluded
    issue .MultipleAssignmentCollectors (across marker id)

structure Adjusted (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (k : raw.Patterns)
    (bs : List raw.Binding) (q : Parser) (a : Point) : Prop
    extends Live w r a q where
  toApart : Apart (.patterns k) m q
  run : ∀ stack, Parser.recover_targets {m with stack := stack} k =
    .ok ((repair false false (bs.map assignmentPat)).any matchesCollect,{q with stack := stack})
  step : Read w (correctAssignment (bs.map assignmentPat)) p a ()
  current : NamesAt q.tree k (fixBindings false bs)
  motion : Motion p a 1
  cost : bill q a ≤ bill m p+1

end

/-! Complete the collector repair and report the first collecting target on excess. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point}

variable {m q : Parser}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {bs : List raw.Binding} {k : raw.Patterns}

variable {n count : Usize} {prior : List raw.Binding} {seen : Bool}

theorem adjustTargets (live : Live w (protect r (.patterns k)) p m)
    (stored : NamesAt m.tree k bs) (room : Space w p) :
    ∃ q a, Adjusted w r m p k bs q a := by
  obtain ⟨len,arity,total⟩ := stored.arity
  obtain ⟨u,run,patch,now⟩ := correctTargets (prior := []) (bs := bs) (n := 0#usize) (count := len)
    stored rfl (by simpa using total) none false
  change NamesAt u k (fixBindings false bs) at now
  have eq : moreThanOne none false bs = excess (bs.map assignmentPat) := by
    rw [targetExcess]
    simp [moreThanOne]
  rw [eq] at run
  have seen : (repair false false (bs.map assignmentPat)).any matchesCollect =
      (targetFirst bs).isSome := by rw [←fixedTargets,hasAfter]
  obtain ⟨ok,apart,cost⟩ := patch.finishLevel live
  cases many : excess (bs.map assignmentPat) with
  | false =>
    refine ⟨_,p,ok,apart,?_,?_,now,(Motion.stay _).weaken (by decide),by omega⟩
    · intro stack
      rw [seen]
      simp [Parser.recover_targets,arity,run,many,markerAfter,core.option.Option.is_some]
    simp only [correctAssignment,many,Bool.false_eq_true,↓reduceIte]
    exact .value _ _
  | true =>
    obtain ⟨id,star,pick,first⟩ := foundAt many
    obtain ⟨_,report,after⟩ := ok.issue room .MultipleAssignmentCollectors (across star id)
    refine ⟨_,_,ok.reading after rfl rfl,⟨apart.toHolds,apart.tables,apart.families⟩,?_,?_,now,Motion.report _ _,?_⟩
    · intro stack
      rw [seen]
      simp [Parser.recover_targets,arity,run,many,markerAfter,first,report,core.option.Option.is_some]
    · simp only [correctAssignment,many,↓reduceIte,pick]
      exact error _ _ _ _
    simp [bill,said] at cost ⊢
    omega

end

end RustM3.Driver
