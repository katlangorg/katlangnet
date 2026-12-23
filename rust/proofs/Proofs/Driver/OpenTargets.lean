import Proofs.Driver.CheckOpen

/-! The extraction emits multiple copies of the final two passes. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.opens

section

variable {u : raw.Tree}

variable {i : Nat}

variable {m q : Parser} {f : Syntax.Form} {n target : raw.Node}

variable {src dest : raw.Bundle}

abbrev FlatParser := Reader × raw.Tree × Vec decimal.Magnitude × Declarations × Stack × Option raw.Node
abbrev RebuildLoop := Usize → Reader → raw.Tree → Vec decimal.Magnitude →
  Declarations → Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result FlatParser
abbrev InspectLoop := Usize → Parser → Slice U16 → raw.Bundle → Result FlatParser

def Rebuilds (f : RebuildLoop) :=
  ∀ i (m : Parser) src dest,
    f i m.input m.tree m.numbers m.declarations m.stack m.result src dest = (do
      let opt ← raw.Tree.item m.tree src i
      match opt with
      | none => .ok (fieldsAt m.input m)
      | some n => do
        let (target,q) ← Parser.normalize_open m n
        let u ← raw.Tree.put q.tree dest target
        f (core.num.Usize.saturating_add i 1#usize) q.input u q.numbers q.declarations
          q.stack q.result src dest)

def Inspects (f : InspectLoop) :=
  ∀ i m text dest, f i m text dest = (do
    let opt ← raw.Tree.item m.tree dest i
    match opt with
    | none => .ok (fieldsAt m.input m)
    | some n => do
      let q ← Parser.check_target m text n
      f (core.num.Usize.saturating_add i 1#usize) q text dest)

/-- Extraction unrolls the branch joins for comma, semicolon and missing
separators. Each copy must satisfy the same ordered loop equations. -/
theorem rebuild0 : Rebuilds Parser.more_targets_loop0 := by
  intro i m src dest
  rw [Parser.more_targets_loop0]
  simp only [lift,bind_ok]
  rfl

theorem inspect1 : Inspects Parser.more_targets_loop1 := by
  intro i m text dest
  rw [Parser.more_targets_loop1]
  simp only [lift,bind_ok]
  rfl

theorem rebuild2 : Rebuilds Parser.more_targets_loop2 := by
  intro i m src dest
  rw [Parser.more_targets_loop2]
  simp only [lift,bind_ok]
  rfl

theorem inspect3 : Inspects Parser.more_targets_loop3 := by
  intro i m text dest
  rw [Parser.more_targets_loop3]
  simp only [lift,bind_ok]
  rfl

theorem rebuild4 : Rebuilds Parser.more_targets_loop4 := by
  intro i m src dest
  rw [Parser.more_targets_loop4]
  simp only [lift,bind_ok]
  rfl

theorem inspect5 : Inspects Parser.more_targets_loop5 := by
  intro i m text dest
  rw [Parser.more_targets_loop5]
  simp only [lift,bind_ok]
  rfl

theorem rebuild6 : Rebuilds Parser.more_targets_loop6 := by
  intro i m src dest
  rw [Parser.more_targets_loop6]
  simp only [lift,bind_ok]
  rfl

theorem inspect7 : Inspects Parser.more_targets_loop7 := by
  intro i m text dest
  rw [Parser.more_targets_loop7]
  simp only [lift,bind_ok]
  rfl

theorem rebuild9 : Rebuilds Parser.more_targets_loop9 := by
  intro i m src dest
  rw [Parser.more_targets_loop9]
  simp only [lift,bind_ok]
  rfl

theorem inspect10 : Inspects Parser.more_targets_loop10 := by
  intro i m text dest
  rw [Parser.more_targets_loop10]
  simp only [lift,bind_ok]
  rfl

theorem rebuild11 : Rebuilds Parser.more_targets_loop11 := by
  intro i m src dest
  rw [Parser.more_targets_loop11]
  simp only [lift,bind_ok]
  rfl

theorem inspect12 : Inspects Parser.more_targets_loop12 := by
  intro i m text dest
  rw [Parser.more_targets_loop12]
  simp only [lift,bind_ok]
  rfl

end

/-! Inspect each normalized target, including originally invalid ones, after all normalization. -/

section

variable {w : SourceFile} {r : Mask} {p : Point} {v z : Reader}

variable {m : Parser} {e : Term} {es : List Term} {n : raw.Node} {loc : source.Span}

variable {dest : raw.Bundle} {k : Usize}

variable {test : InspectLoop}

theorem inspectTargets
    (law : Inspects test) (h : Live w r p m)
    (scan : Scanning r m.tree dest k es) (room : Space w p es.length) :
    let notes := es.flatMap (checkTarget w.s (locAt w p))
    ∃ z, (∀ stack, test k {m with stack := stack} w.text dest =
          .ok (fieldsAt z {m with stack := stack})) ∧
      Live w r (logged p notes) {m with input := z} ∧ notes.length ≤ es.length := by
  induction es generalizing p m k with
  | nil =>
    refine ⟨m.input,?_,by simpa [logged] using h,le_rfl⟩
    intro stack
    simp [law k {m with stack := stack},scan.done]
  | cons e es ih =>
    obtain ⟨n,get,read⟩ := scan.read
    rw [List.length_cons] at room
    have one : Space w p := by unfold Space at room ⊢;omega
    obtain ⟨v,run,ok,len⟩ := checkOpenTarget h read one
    have more : Space w (logged p (checkTarget w.s (locAt w p) e)) es.length := by
      unfold Space at room ⊢
      simp only [logged,List.length_append];omega
    obtain ⟨z,rest,active,count⟩ := ih ok scan.next more
    refine ⟨z,?_,?_,?_⟩
    · intro stack
      rw [law]
      simp only [get,bind_ok,run]
      exact rest stack
    · rw [List.flatMap_cons,logMore]
      exact active
    change (es.flatMap (checkTarget w.s (locAt w p))).length ≤ _ at count
    rw [List.flatMap_cons,List.length_append,List.length_cons];omega

def corrected (loc : source.Span) (es : List Term) := (es.map (normalized loc)).map Prod.snd
def corrections (loc : source.Span) (es : List Term) := (es.map (normalized loc)).flatMap Prod.fst

theorem correctedCount (loc : source.Span) (es : List Term) :
    (corrected loc es).length = es.length := by simp [corrected]

def targetCost (es : List Term) := amounts es + 512 * es.length

theorem targetMore (e : Term) (es : List Term) :
    targetCost (e::es) = amount e + 512 + targetCost es := by
  simp only [targetCost,amounts_cons,List.length_cons];omega

end

/-! Appending one open target leaves the written input suffix unchanged. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point}

variable {x : Pat}

variable {m q : Parser} {e : Term} {es os : List Term} {n target : raw.Node}

variable {written : Option source.Span}

variable {src dest : raw.Bundle} {k : Usize}

theorem rebuildOne
    (h : Live w r p m)
    (open' : r (.items dest)) (old : WrittenItems r m.tree dest os)
    (scan : Scanning r m.tree src k (e::es)) (other : src ≠ dest)
    (small : Bounded e)
    (limit : Slack w m p (amounts os + targetCost (e::es))) :
    let pair := normalized (locAt w p) e
    let a := logged p pair.1
    let tail := core.num.Usize.saturating_add k 1#usize
    ∃ n target, ∃ q : Parser, ∃ t,
      raw.Tree.item m.tree src k = .ok (some n) ∧
      (∀ s, Parser.normalize_open {m with stack := s} n = .ok (target,{q with stack := s})) ∧
      raw.Tree.put q.tree dest target = .ok t ∧
      Live w r a {q with tree := t} ∧ Apart (.items dest) m {q with tree := t} ∧
      WrittenItems r t dest (os++[pair.2]) ∧ Scanning r t src tail es ∧
      bill {q with tree := t} a + amount pair.2 ≤ bill m p + amount e + 512 := by
  obtain ⟨n,get,read⟩ := scan.read
  rw [targetMore] at limit
  obtain ⟨q,target,run,ok,big,saved,cost⟩ := normalize h read small (limit.still (by omega))
  have room : amounts os < Usize.max := by unfold Slack at limit;omega
  obtain ⟨t,put,live,apart,now,price⟩ := putItem ok open' (old.grow big.toExtends) room saved
  have full := (big.apart _).trans apart
  refine ⟨n,target,q,t,get,run,put,live,full,now,?_,by rw [price];exact cost⟩
  apply scan.next.keep (HeldAt full.toHolds open')
  intro x hit
  exact full.bundles hit (by simp [onlySlot,other])

structure Rebuilt (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (dest : raw.Bundle)
    (os es : List Term) (q : Parser) : Prop
    extends Live w r (logged p (corrections (locAt w p) es)) q where
  toApart : Apart (.items dest) m q
  written : WrittenItems r q.tree dest (os++corrected (locAt w p) es)
  cost : bill q (logged p (corrections (locAt w p) es)) + amounts (corrected (locAt w p) es)
    ≤ bill m p + targetCost es

end

/-! Rebuild all entries in source order and preserve the original expressions for earlier diagnostics. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point}

variable {x : Pat}

variable {m q y : Parser} {e : Term} {es os : List Term} {n target : raw.Node}
  {loc : source.Span}

variable {written : Option source.Span}

variable {src dest : raw.Bundle} {k : Usize}

theorem correctionStep (loc : source.Span) (e : Term) (es : List Term) :
    corrections loc (e::es) = (normalized loc e).1 ++ corrections loc es := by
  simp [corrections]

theorem correctedStep (loc : source.Span) (e : Term) (es : List Term) :
    corrected loc (e::es) = (normalized loc e).2 :: corrected loc es := rfl

theorem rebuildTargets {loop : RebuildLoop}
    (law : Rebuilds loop)
    (h : Live w r p m)
    (open' : r (.items dest)) (old : WrittenItems r m.tree dest os)
    (scan : Scanning r m.tree src k es) (other : src ≠ dest)
    (small : RowBound es)
    (limit : Slack w m p (amounts os + targetCost es)) :
    ∃ q : Parser, (∀ s, loop k m.input m.tree m.numbers m.declarations s m.result src dest =
          .ok (fieldsAt q.input {q with stack := s})) ∧ Rebuilt w r m p dest os es q := by
  induction es generalizing p m k os with
  | nil =>
    have zero : amounts [] = 0 := rfl
    refine ⟨m,?_,by simpa [corrections,logged] using h,(Base.refl m).apart _,
      by simpa [corrected] using old,?_⟩
    · intro s
      rw [law k {m with stack := s}]
      simp [scan.done]
    simp [logged,corrections,corrected,targetCost,zero]
  | cons e es ih =>
    let pair := normalized (locAt w p) e
    let a := logged p pair.1
    obtain ⟨n,target,y,t,get,normalize,put,ok,apart,written,tail,cost⟩ :=
      rebuildOne h open' old scan other (small e (by simp)) limit
    have slack : Slack w {y with tree := t} a (amounts (os++[pair.2]) + targetCost es) := by
      apply limit.after
      rw [targetMore,amounts_append,amounts_one]
      change bill _ a + amount pair.2 ≤ _ at cost
      omega
    obtain ⟨q,run,done⟩ := ih ok written tail
      (fun x mem => small x (List.mem_cons_of_mem _ mem)) slack
    have place : locAt w a = locAt w p := rfl
    refine ⟨q,?_,?_,apart.trans done.toApart,?_,?_⟩
    · intro s
      rw [law k {m with stack := s}]
      simp [get,normalize,put]
      exact run s
    · rw [correctionStep,logMore]
      exact done.toLive
    · rw [correctedStep,←List.singleton_append,←List.append_assoc]
      exact done.written
    rw [correctionStep,logMore,correctedStep,amounts_cons,targetMore]
    have paid := done.cost
    rw [place] at paid
    change bill q (logged a _) + _ ≤ bill {y with tree := t} a + _ at paid
    unfold a pair at *
    omega

end

end RustM3.Driver
