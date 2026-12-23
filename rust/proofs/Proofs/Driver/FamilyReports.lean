import Proofs.Driver.ArmFile
import Proofs.Driver.Progress

/-! Cursor and remaining suffix for the three family scans. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {r : Mask} {t : raw.Tree} {a : Point}

variable {x : Pat} {j : Nat}

variable {s : Source} {arms : List Syntax.Arm} {b : Syntax.Arm} {cs : raw.Clauses} {f : Family}

variable {k : Usize} {tail : List Syntax.Arm} {c : raw.Clause} {fact : Facts}

structure Window (s : Source) (r : Mask) (t : raw.Tree) (cs : raw.Clauses)
    (f : Family) (k : Usize) (tail : List Syntax.Arm) : Prop where
  size : cs.branches.val.length = k.val + tail.length
  paired : ∀ ⦃j x⦄, tail[j]? = some x →
    ∃ c a, cs.branches.val[k.val+j]? = some c ∧ f.facts.val[k.val+j]? = some a ∧ Field s r t c a x

theorem window (h : Fields s r t cs.branches.val f.facts.val arms)
    (k : Usize) (lt : k.val ≤ arms.length) : Window s r t cs f k (arms.drop k.val) := by
  refine ⟨?_,?_⟩
  · rw [h.length.1,List.length_drop];omega
  intro j x hit
  rw [List.getElem?_drop] at hit
  exact h.nth hit

theorem Window.head (h : Window s r t cs f k (b::tail)) :
    ∃ c a, cs.branches.val[k.val]? = some c ∧ f.facts.val[k.val]? = some a ∧ Field s r t c a b :=
  h.paired (j := 0) rfl

theorem Window.more (h : Window s r t cs f k (b::tail)) :
    k.val < cs.branches.val.length := by simp [h.size]

theorem Window.next (h : Window s r t cs f k (b::tail)) :
    (Layout.inc k).val = k.val + 1 := Layout.inc_val _ (h.more.trans_le cs.branches.property)

theorem Window.later (h : Window s r t cs f k (b::tail)) :
    Window s r t cs f (Layout.inc k) tail := by
  refine ⟨by rw [h.size,h.next,List.length_cons];omega,?_⟩
  intro j x hit
  rw [h.next,Nat.add_assoc,Nat.add_comm 1]
  exact h.paired (j := j+1) hit

theorem Field.name (h : Field s r t c fact b) : c.name = (Grammar.armHead b).nameSpan :=
  (congrArg Syntax.Head.nameSpan h.header).symm

theorem Field.extent (h : Field s r t c fact b) : c.extent = (Grammar.armHead b).whole :=
  (congrArg Syntax.Head.whole h.header).symm

theorem Field.marker (h : Field s r t c fact b) : c.marker = (Grammar.armHead b).marked :=
  (congrArg Syntax.Head.marked h.header).symm

theorem Field.bad (h : Field s r t c fact b) : c.recovered = (Grammar.armHead b).recovered :=
  (congrArg Syntax.Head.recovered h.header).symm

end

/-! Mismatches before and at the first intact head contribute no arity reports. -/

section

variable {p a : Point}

variable {i j : Nat}

variable {arms : List Syntax.Arm} {b : Syntax.Arm} {n : Nat}

variable {k : Usize} {tail : List Syntax.Arm}

variable {out : Bool} {locId : source.Span} {ref expected : Nat}

def mismatchAt (locId : source.Span) (ref expected : Nat) (out : Bool)
    (pair : Syntax.Arm × Nat) : Option Message :=
  let (a,i) := pair
  let h := Grammar.armHead a
  let n := Grammar.arity out a
  if !h.recovered && expected != n then
    some ⟨.arity locId ref expected i n out,some h.whole,.Error⟩
  else none

def differences (locId : source.Span) (ref expected : Nat) (out : Bool)
    (tail : List Syntax.Arm) (i : Nat) :=
  (tail.zipIdx i).filterMap (mismatchAt locId ref expected out)

theorem errorsAtMost (locId : source.Span) (ref expected : Nat) (out : Bool)
    (tail : List Syntax.Arm) (i : Nat) :
    (differences locId ref expected out tail i).length ≤ tail.length := by
  unfold differences
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem differenceCons (locId : source.Span) (ref expected : Nat) (out : Bool)
    (tail : List Syntax.Arm) (i : Nat) (b : Syntax.Arm) :
    differences locId ref expected out (b::tail) i =
      (mismatchAt locId ref expected out (b,i)).toList ++ differences locId ref expected out tail (i+1) := by
  rw [differences,List.zipIdx_cons,List.filterMap_cons]
  cases mismatchAt locId ref expected out (b,i) <;> rfl

theorem differencesSuffix (get : arms[baseAt arms]? = some b)
    (locId : source.Span) (out : Bool) :
    let j := baseAt arms
    let size := Grammar.arity out b
    differences locId j size out arms 0 =
      differences locId j size out (arms.drop (j+1)) (j+1) := by
  let j := baseAt arms
  let size := Grammar.arity out b
  let one := mismatchAt locId j size out
  have within : j < arms.length := (List.getElem?_eq_some_iff.mp get).choose
  have skip : ((arms.take (j+1)).zipIdx).filterMap one = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨a,k⟩ mem
    have read : (arms.take (j+1))[k]? = some a := List.mem_zipIdx_iff_getElem?.mp mem
    have before := (List.getElem?_eq_some_iff.mp read).choose
    rw [List.length_take] at before
    rw [List.getElem?_take_of_lt (by omega)] at read
    rcases Nat.lt_or_eq_of_le (show k ≤ j by omega) with lt|rfl
    · obtain ⟨pos,eq⟩ := List.getElem?_eq_some_iff.mp read
      have early : intact arms[k] = false := List.not_of_lt_findIdx (xs := arms) (p := intact) lt
      rw [eq] at early
      simp only [one,mismatchAt]
      simp [intact] at early
      simp [early]
    rw [get] at read
    have same := Option.some.inj read
    cases same
    simp [one,mismatchAt,size]
  have append := List.take_append_drop (j+1) arms
  have eq := congrArg (fun xs => (xs.zipIdx).filterMap one) append
  simp only [List.zipIdx_append,List.filterMap_append,skip,List.nil_append,
    List.length_take,min_eq_left (show j+1 ≤ arms.length from within),Nat.zero_add] at eq
  exact eq.symm

end

/-! The first difference from the marker on the opening branch is the only one reported. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {x : Pat}

variable {s : Source} {head : Syntax.Head} {idx : Usize} {b : Syntax.Arm} {n : Nat}
  {cs : raw.Clauses} {f : Family} {m : Parser}

variable {k : Usize} {tail : List Syntax.Arm} {first c : raw.Clause}

def mixed (first : raw.Clause) (tail : List Syntax.Arm) :=
  (tail.find? (fun b => (Grammar.armHead b).marked.isSome != first.marker.isSome)).map
    (fun b => (Grammar.armHead b).whole)

theorem mixedScan (get : m.tree.groups.val[idx.val]? = some cs)
    (h : Window s r m.tree cs f k tail) (first : raw.Clause) :
    Parser.first_mixed_loop m idx first k = .ok (mixed first tail) := by
  induction tail generalizing k with
  | nil =>
    have done : k ≥ alloc.vec.Vec.len cs.branches := by
      change cs.branches.val.length ≤ k.val
      rw [h.size];simp
    rw [Parser.first_mixed_loop,Fragment.clausesAt get,bind_ok,ite_eq_left done]
    rfl
  | cons a xs ih =>
    obtain ⟨c,x,at',_,row⟩ := h.head
    have room : ¬k ≥ alloc.vec.Vec.len cs.branches := Nat.not_le_of_lt h.more
    rw [Parser.first_mixed_loop,Fragment.clausesAt get,bind_ok,ite_eq_right room,
      readBranch get at',bind_ok]
    have next := ih h.later
    unfold mixed at next ⊢
    rw [List.find?_cons]
    cases mark : c.marker <;> cases init : first.marker <;>
      simp [←row.marker,mark,init,core.option.Option.is_some,row.extent,lift] at next ⊢ <;>
      exact next

def logged (p : Point) (ms : List Message) : Point := {p with notes := p.notes ++ ms}

theorem logMore (p : Point) (xs ys : List Message) :
    logged p (xs ++ ys) = logged (logged p xs) ys := by simp [logged]

theorem logMotion (p : Point) {ms : List Message} (h : ms.length ≤ n) :
    Motion p (logged p ms) n :=
  ⟨le_rfl,le_rfl,by simp [logged,h],rfl,rfl,rfl,rfl⟩

theorem logRule (w : SourceFile) (p : Point) (ms : List Message) :
    Read w (Grammar.record ms) p (logged p ms) () := .view (.pass (.value _ _))

end

/-! Marker and per-arm diagnostics preserve source locations and ordering. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v z : Reader}

variable {s : Source} {b : Syntax.Arm} {g : Group}

variable {first : raw.Clause} {fact : Facts}

def markReport (v : Reader) (first : raw.Clause) (o : Option source.Span) :
    Result (Reader × raw.Clause) :=
  match o with
  | none => .ok (v,first)
  | some loc => do
    let r ← Reader.error v (.MixedMarkers first.name) loc
    Result.ok (r,first)

theorem markCheck (h : At w r t p v) (room : Space w p)
    (prior : Field w.s r t first fact g.first) :
    ∃ z, markReport v first (mixed first g.rest) = .ok (z,first) ∧
      At w r t (logged p (markerMismatch g)) z ∧ (markerMismatch g).length ≤ 1 := by
  let differs := fun b : Syntax.Arm =>
    (Grammar.armHead b).marked.isSome != (Grammar.armHead g.first).marked.isSome
  unfold markerMismatch mixed
  rw [prior.marker]
  cases found : g.rest.find? differs with
  | none =>
    unfold differs at found
    simp only [found]
    exact ⟨v,rfl,by simpa [logged] using h,by simp⟩
  | some b =>
    unfold differs at found
    simp only [found]
    obtain ⟨_,get,after⟩ := h.issue room (.MixedMarkers first.name) (Grammar.armHead b).whole
    rw [prior.name] at get after
    exact ⟨_,by simp [markReport,prior.name,get],after,le_rfl⟩

def clauseNote (v : Reader) (flag : Bool) (why : Problem) (loc : source.Span)
    (first : raw.Clause) : Result (Reader × raw.Clause) :=
  if flag then do
    let r ← Reader.error v why loc
    Result.ok (r,first)
  else .ok (v,first)

theorem noteMaybe (h : At w r t p v) (room : Space w p)
    (flag : Bool) (why : Problem) (loc : source.Span) (first : raw.Clause)
    (plain : Plain why) (usual : reserved (Grammar.report why loc plain) = false) :
    let ms := if flag then [Grammar.report why loc plain] else []
    ∃ z, clauseNote v flag why loc first = .ok (z,first) ∧ At w r t (logged p ms) z ∧
      ms.length ≤ 1 := by
  cases flag with
  | false => exact ⟨v,rfl,by simpa [logged] using h,by simp⟩
  | true =>
    obtain ⟨_,run,after⟩ := h.issue room why loc plain usual
    exact ⟨_,by simp [clauseNote,run],after,le_rfl⟩

end

/-! A reported arity mismatch carries both branch indices and both structural counts. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v z : Reader}

variable {s : Source} {b : Syntax.Arm}

variable {k : Usize} {c : raw.Clause} {fact : Facts}

variable {locId : source.Span} {ref expected actual : Usize} {out : Bool}

def arityError (v : Reader) (locId : source.Span) (ref expected k actual : Usize)
    (out : Bool) (c : raw.Clause) : Result Reader :=
  if c.recovered then .ok v
  else if expected != actual then
    Reader.error v (.BranchArity locId ref expected k actual out) c.extent
  else .ok v

theorem arityReport (h : At w r t p v) (room : Space w p)
    (read : Field w.s r t c fact b) (value : actual.val = Grammar.arity out b)
    (locId : source.Span) (ref expected k : Usize) :
    let slice := (mismatchAt locId ref.val expected.val out (b,k.val)).toList
    ∃ z, arityError v locId ref expected k actual out c = .ok z ∧
      At w r t (logged p slice) z ∧ slice.length ≤ 1 := by
  dsimp only [mismatchAt]
  unfold arityError
  rw [←read.bad,←read.extent,←value]
  cases c.recovered with
  | true => exact ⟨v,rfl,by simpa [logged] using h,by simp⟩
  | false =>
    by_cases same : expected = actual
    · subst actual
      refine ⟨v,by simp,?_,by simp⟩
      simpa [logged] using h
    obtain ⟨_,run,ready⟩ := h.report (what := .BranchArity locId ref expected k actual out) room
      c.extent (fun _ _ => .arity) rfl
    have ne : expected.val ≠ actual.val := mt UScalar.eq_of_val_eq same
    exact ⟨_,by simpa [same] using run,by simpa [ne,logged,said] using ready,by simp [ne]⟩

end

end RustM3.Driver
