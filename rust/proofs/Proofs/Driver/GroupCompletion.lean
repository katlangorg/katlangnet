import Proofs.Driver.ArityReports

/-! The four deferred diagnostic groups are emitted in order, within the reserved space. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {p : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {arms : List Syntax.Arm} {idx : Usize} {b : Syntax.Arm} {n : Nat}
  {cs : raw.Clauses} {f : Family} {m y : Parser} {g : Group}

variable {first : raw.Clause}

variable {loop : FlagLoop}

def checkAll (m : Parser) (idx : raw.Group) (_cs : raw.Clauses) (loop : FlagLoop) :
    Result Parser := do
  let first ← Tree.branch m.tree idx 0#usize
  let mismatch ← Parser.first_mixed m idx first
  let (r,x) ← markReport m.input first mismatch
  let v ← loop r x 0#usize
  let f ← Declarations.family m.declarations idx
  compareBoth {m with input := v} idx f.reference

def deferredChecks (g : Group) :=
  markerMismatch g ++ g.arms.flatMap (inappropriate g.id) ++
    mismatches g false ++ mismatches g true

set_option maxHeartbeats 1500000 in
theorem checkAllArms (get : m.tree.groups.val[idx.val]? = some cs)
    (metaAt : m.declarations.families.val[idx.val]? = some f)
    (fields : Fields w.s r m.tree cs.branches.val f.facts.val g.arms)
    (baseline : Reference g.arms f.reference)
    (step : ChecksFlags loop m.tree m.declarations idx (alloc.vec.Vec.len cs.branches))
    (start : At w r m.tree p m.input) (room : Space w p (6*g.arms.length)) :
    ∃ z, (∀ stack, checkAll {m with stack := stack} idx cs loop = .ok {m with input := z,stack := stack}) ∧
      At w r m.tree (logged p (deferredChecks g)) z ∧ (deferredChecks g).length ≤ 6*g.arms.length := by
  have one : 1 ≤ g.arms.length := Nat.succ_pos _
  obtain ⟨first,x,hit,_,prior⟩ := fields.nth (n := (0#usize).val) (b := g.first) rfl
  have mixedResult (stack : Stack) : Parser.first_mixed {m with stack := stack} idx first = .ok (mixed first g.rest) := by
    exact mixedScan (m := {m with stack := stack}) get (window fields 1#usize one) first
  obtain ⟨v,run,after,cost⟩ := markCheck start (by unfold Space at *;omega) prior
  obtain ⟨z,scan,ready,amount⟩ := checkFlags get metaAt first
    (window fields 0#usize (Nat.zero_le _)) rfl step after ((logMotion _ cost).space room (by simp;omega))
  rw [prior.name] at amount ready
  change (g.arms.flatMap (inappropriate g.id)).length ≤ 2*g.arms.length at amount
  change At w r m.tree (logged (logged p (markerMismatch g)) (g.arms.flatMap (inappropriate g.id))) z at ready
  have moved := (logMotion p cost).trans (logMotion _ amount)
  obtain ⟨y,finish,done⟩ := arityEnd (m := {m with input := z}) (f := f) get fields baseline ready
    (moved.space room (by omega))
  refine ⟨y,?_,?_,?_⟩
  · intro stack
    simp [checkAll,readBranch get hit,mixedResult,run,scan,readFamily metaAt,finish]
  · simp only [deferredChecks,logMore] at done ⊢
    exact done
  have := mismatchesCount g false
  have other := mismatchesCount g true
  simp only [deferredChecks,List.length_append];omega

end

/-! The real finalization step implements ordinary or conditional classification and all checks. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v z : Reader}

variable {data : List (List Pat)} {x : Pat}

variable {s : Source} {arms : List Syntax.Arm} {idx : Usize} {b : Syntax.Arm} {n : Nat}
  {cs : raw.Clauses} {f : Family} {tag : Bool} {m : Parser} {g : Group}

variable {first : raw.Clause} {fact : Facts}

def closedTree (t : raw.Tree) (idx : raw.Group) (cs : raw.Clauses) (kind : raw.Grouping) :=
  match kind with
  | .Ordinary => Fragment.setGroup t idx {cs with grouping := .Ordinary}
  | .Conditional => t

structure CheckedGroup (w : SourceFile) (r : Mask) (m : Parser) (idx : raw.Group)
    (cs : raw.Clauses) (g : Group) (p : Point) (v : Reader) : Prop where
  run : ∀ stack, Parser.complete_group {m with stack := stack} idx = .ok
    {m with input := v, tree := closedTree m.tree idx cs g.data.kind,stack := stack}
  after : At w r m.tree (logged p (familyChecks g)) v
  cost : (familyChecks g).length ≤ 6*g.arms.length

theorem conditionalGroup (get : m.tree.groups.val[idx.val]? = some cs)
    (metaAt : m.declarations.families.val[idx.val]? = some f)
    (info : Assembled w.s r m.tree cs f g.arms tag)
    (start : At w r m.tree p m.input) (room : Space w p (6*g.arms.length))
    (kind : g.data.kind = .Conditional) {loop : FlagLoop}
    (step : ChecksFlags loop m.tree m.declarations idx (alloc.vec.Vec.len cs.branches))
    (law : ∀ stack, Parser.complete_group {m with stack := stack} idx = checkAll {m with stack := stack} idx cs loop) :
    ∃ z, CheckedGroup w r m idx cs g p z := by
  obtain ⟨z,run,after,size⟩ :=
    checkAllArms get metaAt info.stored info.reference step start room
  refine ⟨z,?_,?_,?_⟩
  · intro stack;rw [kind,law];exact run stack
  · rw [familyChecks,kind];exact after
  rw [familyChecks,kind];exact size

set_option maxHeartbeats 1300000 in
theorem checkGroup (get : m.tree.groups.val[idx.val]? = some cs)
    (metaAt : m.declarations.families.val[idx.val]? = some f)
    (info : Assembled w.s r m.tree cs f g.arms tag)
    (start : At w r m.tree p m.input) (room : Space w p (6*g.arms.length)) :
    ∃ z, CheckedGroup w r m idx cs g p z := by
  have one : alloc.vec.Vec.len cs.branches = 1#usize ↔ g.rest = [] := by
    simp [eqval,info.stored.length.1,Group.arms]
  by_cases single : g.rest = []
  · obtain ⟨_,x,_,read,row⟩ := info.stored.nth (n := (0#usize).val) (b := g.first) rfl
    obtain ⟨_,fact⟩ := row.summary
    have correct : g.data.kind = (if x.ordinary then .Ordinary else .Conditional) := by
      simp only [fact.eligible,Group.data,Group.arms,single]
      cases g.first;rfl
    cases ordinary : x.ordinary with
    | true =>
      have kind : g.data.kind = .Ordinary := by simp [correct,ordinary]
      refine ⟨m.input,?_,?_,?_⟩
      · intro stack
        rw [kind]
        rw [Parser.complete_group,Fragment.clausesAt get,bind_ok,ite_eq_left (one.mpr single),
          readFamily metaAt,bind_ok,readFact read,bind_ok,ite_eq_left ordinary,Fragment.writableGroup get]
        simp [closedTree]
      · simpa [familyChecks,kind,logged] using start
      simp [familyChecks,kind]
    | false =>
      apply conditionalGroup get metaAt info start room (by simp [correct,ordinary]) (singleFlagStep _ _ _ _)
      intro stack
      simp only [Parser.complete_group,Fragment.clausesAt get,bind_ok,ite_eq_left (one.mpr single),
        readFamily metaAt,readFact read,ordinary,Bool.false_eq_true,↓reduceIte,checkAll]
      rfl
  have kind : g.data.kind = .Conditional := by
    unfold Group.data Group.arms
    cases g.first;cases h : g.rest <;> first | rfl | contradiction
  apply conditionalGroup get metaAt info start room kind (manyFlagStep _ _ _ _)
  intro stack
  simp only [Parser.complete_group,Fragment.clausesAt get,bind_ok,ite_eq_right (mt one.mp single)]
  rfl

end

/-! A family slot write preserves the rest of the arena and the root preflight witnesses. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point}

variable {x : Pat} {i j : Nat}

variable {arms : List Syntax.Arm} {head : Syntax.Head} {idx : Usize} {b : Syntax.Arm}
  {cs : raw.Clauses} {f : Family} {tag : Bool} {m q : Parser} {g : Group}

variable {k : Usize} {first : raw.Clause} {fact : Facts}

def updateGroup (m : Parser) (idx : raw.Group) (cs : raw.Clauses) (f : Family) :=
  {m with tree := Fragment.setGroup m.tree idx cs, declarations := Fragment.setFamily m.declarations idx f}

theorem alteredGroup (t : raw.Tree) (idx : raw.Group) (cs : raw.Clauses)
    (open' : r (.group idx)) : Holds t r (Fragment.setGroup t idx cs) := by
  refine {(Holds.now t r) with groups := ?_}
  intro i x get free
  have ne : i.val ≠ idx.val := fun eq => free (UScalar.eq_of_val_eq eq ▸ open')
  change (write t.groups idx cs).val[i.val]? = some x
  rwa [Arena.untouched _ _ _ _ ne]

theorem groupSlot (m : Parser) (idx : raw.Group) (cs : raw.Clauses) (f : Family) (p : Point) :
    bill (updateGroup m idx cs f) p = bill m p := by
  simp [updateGroup,Fragment.setGroup,Fragment.setFamily,bill,write_val]

theorem groupBase (g : Base m q) (fresh : m.tree.groups.val.length ≤ idx.val)
    (families : m.declarations.families.val.length ≤ idx.val)
    (cs : raw.Clauses) (f : Family) : Base m (updateGroup q idx cs f) := by
  refine ⟨{g.toExtends with groups := ?_},g.tables,?_⟩
  · intro j x hit
    have := (List.getElem?_eq_some_iff.mp hit).choose
    change (write q.tree.groups idx cs).val[j]? = some x
    rw [Arena.untouched _ _ _ _ (by omega)]
    exact g.groups hit
  intro j x hit
  have := (List.getElem?_eq_some_iff.mp hit).choose
  change (write q.declarations.families idx f).val[j]? = some x
  rw [Arena.untouched _ _ _ _ (by omega)]
  exact g.families hit

theorem Live.updateGroup (h : Live w r p m)
    (open' : r (.group idx)) (new : raw.Clauses) (kind : new.grouping = .Conditional)
    (f : Family) : Live w r p (Driver.updateGroup m idx new f) := by
  have keep := alteredGroup m.tree idx new open'
  refine ⟨h.toAt.transport keep (Preserves.refl _ _),h.numbers,h.holes,h.assignments,
    by simp [Driver.updateGroup,Fragment.setGroup,Fragment.setFamily,write_val,h.groups],?_,?_⟩
  · intro i x get tag
    change (write m.tree.groups idx new).val[i.val]? = some x at get
    by_cases same : i.val = idx.val
    · have lt : idx.val < m.tree.groups.val.length := h.ownedSlots _ open'
      simp [write_val,same,lt] at get
      subst x
      rw [kind] at tag
      contradiction
    rw [Arena.untouched _ _ _ _ same] at get
    obtain ⟨free,fact,k,head,b,arms,hit,read,eq,saved⟩ := h.cert i x get tag
    refine ⟨free,fact,k,head,b,arms,?_,read,eq,saved.after keep⟩
    change (write m.declarations.families idx f).val[i.val]? = some fact
    rwa [Arena.untouched _ _ _ _ same]
  intro k used
  have old := h.ownedSlots _ used
  cases k <;> first | exact old | simpa [Driver.updateGroup,Fragment.setGroup,existsAt,write_val] using old

end

end RustM3.Driver
