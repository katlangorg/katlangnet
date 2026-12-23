import Proofs.Driver.FirstArm

/-! Checks of the reference arity use the first intact head in the updated vector. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

variable {i : Nat}

variable {s : Source} {g : Group} {more : List Group} {idx : Usize} {b : Syntax.Arm}
  {m q : Parser}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {fact : signatures.Facts}
variable {arms : List Syntax.Arm} {cs : raw.Clauses} {f : Family} {tag : Bool}
  {head' : Syntax.Head}

variable {ref : Usize} {c : raw.Clause} {prev : Option (raw.Patterns × Usize)}

variable {line : Usize} {op : Parser → Result Parser}

theorem compareFreshArm
    (g : Growing w r m idx cs f arms tag c fact head' body line id)
    (h : At w r m.tree p v) (room : Space w p)
    (more : IntactAppend w.s arms head' body id ref b)
    (used : f.reference = some ref) :
    Accepted w r m idx cs (allArms arms head' body) tag p
      (fun q => arityCheck q idx cs f v c fact line ref)
      (reportArm w.s id arms head') := by
  obtain ⟨prior,_,pos,_,ok⟩ := g.fields.nth more.stored
  have br := readBranch (i := ref) g.stored pos
  have keep := alteredGroup m.tree idx cs g.open'
  obtain ⟨a,priorArity,prev⟩ := levelArity (ok.parameters keep)
  obtain ⟨n,current,len⟩ := levelArity (g.entry.parameters keep)
  change n.val = head'.parameters.length at len
  have reference : Reference (allArms arms head' body) f.reference := used.symm ▸ more.atRef
  have cover := more.cover
  rw [more.read]
  by_cases same : a = n
  · have eq : head'.parameters.length = (Grammar.armHead b).parameters.length := by rw [←len,←prev,same]
    rw [compareArms,ite_eq_right (by simp [eq])]
    simp only [qualifies,more.good,eq,more.different,beq_self_eq_true,Bool.not_false,Bool.true_and] at cover
    apply Accepted.before (op := fun q => reachCheck q idx cs f v c fact line)
    · cases e : covering w.s arms with
      | none => rw [←e];exact g.literal h more.good reference cover e
      | some a => rw [←e];exact g.warn h room reference cover e
    intro stack
    simp [arityCheck,br,priorArity,current,same]
  have ne : head'.parameters.length ≠ (Grammar.armHead b).parameters.length :=
    fun e => same (UScalar.eq_of_val_eq (by omega))
  rw [compareArms,ite_eq_left (by simp [ne])]
  have exact' : covering w.s (allArms arms head' body) = covering w.s arms := by
    simp [cover,qualifies,ne]
  apply Accepted.same h (g.seal reference (by rw [exact'];exact g.leader))
  intro stack
  have different : a.val ≠ n.val := fun e => same (UScalar.eq_of_val_eq e)
  simp [arityCheck,br,priorArity,current,different]

end

/-! Visibility is followed by the duplicate error even when the new head is syntactically eligible. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v : Reader}

variable {i : Nat}

variable {s : Source} {g : Group} {idx : Usize} {m q : Parser}

variable {next : Items} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {fact : signatures.Facts}
variable {arms : List Syntax.Arm} {cs : raw.Clauses} {f : Family} {old : Option Group}
  {tag bad : Bool} {head' : Syntax.Head}

variable {ref : Usize} {c : raw.Clause}

variable {line count : Usize}

theorem duplicateReference {current : Option Usize} (old : Reference arms current)
    (dupe : presentIn s head'.parameters arms = true)
    (count : Usize) (body : Syntax.Scope) :
    Reference (allArms arms head' body) (some (current.getD count)) ∧
    covering s (allArms arms head' body) = covering s arms := by
  cases current with
  | none => rw [old.newClass] at dupe;contradiction
  | some i =>
    obtain ⟨eq,lt⟩ := old
    have old : Reference arms (some i) := ⟨eq,lt⟩
    have hit : baseArm arms = some arms[i.val] := by rw [baseArm,eq,List.getElem?_eq_getElem lt]
    refine ⟨(old.kept _).1,?_⟩
    simp [allArms,coverMore _ old hit,qualifies,dupe]

theorem Growing.duplicate
    (g : Growing w r m idx cs f arms tag c fact head' body line id)
    (h : At w r m.tree p v) (room : Space w p)
    (old : Reference arms f.reference)
    (good : head'.recovered = false)
    (dupe : presentIn w.s head'.parameters arms = true)
    (count : Usize) :
    Accepted w r m idx cs (allArms arms head' body) tag p
      (fun q => commitArm q idx cs f v c fact line count false)
      (reportArm w.s id arms head') := by
  obtain ⟨_,step,now⟩ := h.issue room (.DuplicateBranch head'.nameSpan) head'.whole
  obtain ⟨ref,cover⟩ := duplicateReference old dupe count body
  have next := g.record (some (f.reference.getD count))
  have assembled := next.seal ref (by rw [cover];exact g.leader)
  have name' : c.name = head'.nameSpan := g.entry.name
  have span : c.extent = head'.whole := g.entry.extent
  have valid : c.recovered = false := g.entry.bad.trans good
  refine ⟨_,_,_,?_,?_,now,Motion.report _ _,assembled⟩
  · intro t
    cases prior : f.reference <;> simp [commitArm,valid,prior,step,name',span]
  simp only [reportArm,good,dupe,Bool.false_eq_true,↓reduceIte]
  exact (error _ _ _ _).seq (.value _ _)

end

/-! The three insertion paths produce a completed family for the current scope. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v : Reader}

variable {s : Source} {g : Group} {more : List Group} {idx : Usize} {m q : Parser}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {fact : signatures.Facts}
variable {arms : List Syntax.Arm} {cs : raw.Clauses} {f : Family} {old : Option Group}
  {tag bad fresh : Bool} {head' : Syntax.Head}

variable {ref : Usize} {c : raw.Clause}

variable {line count : Usize}

theorem commitKnown (g : Growing w r m idx cs f arms tag c fact head' body line id)
    (h : At w r m.tree p v) (room : Space w p)
    (old : Reference arms f.reference)
    (distinct : head'.recovered = false → fresh = !presentIn w.s head'.parameters arms)
    (pos : count.val = arms.length) :
    Accepted w r m idx cs (allArms arms head' body) tag p
      (fun q => commitArm q idx cs f v c fact line count fresh)
      (reportArm w.s id arms head') := by
  have bad : c.recovered = head'.recovered := g.entry.bad
  cases good : head'.recovered with
  | true =>
    have unchanged : covering w.s (allArms arms head' body) = covering w.s arms :=
      coverBad _ old good
    have assembled := g.seal (old.bad good).1 (by rw [unchanged];exact g.leader)
    simp only [reportArm,good,↓reduceIte]
    apply Accepted.same h assembled
    intro stack
    simp [commitArm,bad,good]
  | false =>
    rw [distinct good]
    cases hit : presentIn w.s head'.parameters arms with
    | true => exact g.duplicate h room old good hit count
    | false =>
      obtain ⟨base,more⟩ := intactMore old good hit pos id body
      let ref := f.reference.getD count
      have check := compareFreshArm (g.record (some ref)) h room more rfl
      apply check.before
      intro t
      cases eq : f.reference <;> simp [commitArm,bad,good,eq,ref]

end

/-! The installed head and code survive the right hand side. -/

section

variable {w : SourceFile} {t : raw.Tree} {p : Point}

variable {ps : List Pat}

variable {s : Source} {idx : Usize} {ids : List raw.Group} {names : ByName} {word : Word}
  {m q y : Parser} {zone : Zone} {items : Items} {xs : List Action}

open Machine (Steps dispatch)

variable {loc : source.Span} {rows : raw.Bundle}

variable {first : Usize}
variable {st : HeadStart} {k : catalog.Key} {fact : signatures.Facts}
variable {cs : raw.Clauses} {f : Family} {old : Option Group} {bad fresh : Bool}

def familyId (w : SourceFile) (st : HeadStart) := (w.s.word st.first.val).span

def initialArms (w : SourceFile) (st : HeadStart) (items : Items) :=
  oldArms (familyFor w.s items (familyId w st))

def initialPublic (w : SourceFile) (st : HeadStart) (items : Items) :=
  oldPublic st.public (familyFor w.s items (familyId w st))

structure ReservedArm (w : SourceFile) (zone : Zone) (m : Parser) (items : Items)
    (ids : List raw.Group) (names : ByName) (idx : raw.Group) (st : HeadStart)
    (ps : List Pat) (fact : signatures.Facts) (bad fresh : Bool) : Prop
    extends Home w zone m items ids names idx (familyId w st) where
  bound : st.first.val < w.s.page.words.length
  params : Saved (zone.activeMask ids) m.tree (.level st.parameters) (.patterns ps)
  summary : ∃ k, CheckedFacts w.s ps fact k (bad = false)
  found : ∃ cs f, m.tree.groups.val[idx.val]? = some cs ∧
    m.declarations.families.val[idx.val]? = some f ∧
    Keyed w.s (zone.activeMask ids) m.tree cs f (initialArms w st items)
      (initialPublic w st items) ps bad fresh

theorem ReservedArm.grow (h : ReservedArm w zone m items ids names idx st ps fact bad fresh)
    (big : Base m q) :
    ReservedArm w zone q items ids names idx st ps fact bad fresh := by
  obtain ⟨cs,f,loc,get,keyed⟩ := h.found
  have keep := supports big.toExtends (zone.activeMask ids)
  exact ⟨h.toHome.grow big,h.bound,h.params.after keep,h.summary,cs,f,big.groups loc,
    big.families get,keyed.after keep⟩

def clauseOp (st : HeadStart) (marker : Option source.Span) (idx : raw.Group) (bad fresh : Bool)
    (fact : signatures.Facts) (rows : raw.Bundle) : BodyStep :=
  .Clause ⟨st,marker,idx,bad,fresh,fact,rows⟩

theorem reserveArm
    (header : ScannedHeader w zone m p items st ps k fact bad ids names)
    (budget : Allows w m p xs (unitsFor items+pieces ps+360))
    (marker : Option source.Span) :
    ∃ q idx js after fresh, ReservedArm w zone q items js after idx st ps fact bad fresh ∧
      Live w (zone.activeMask js) p q ∧ bill q p ≤ bill m p+1 ∧
      (∀ t, joinFamily {m with stack := t} st marker fact k bad =
        beginRows (clauseOp st marker idx bad fresh fact) {q with stack := t}) := by
  obtain ⟨y,idx,js,after,h⟩ := findAny header budget
  have space : (initialArms w st items).length < Usize.max := by
    have le : (initialArms w st items).length ≤ familyUnits items.groups := h.armLimit
    unfold Allows unitsFor at budget
    omega
  obtain ⟨q,fresh,cs,f,step,home,live,tree,paid,loc,get,checked⟩ :=
    insertSlot h.old h.toHome h.toLive header.summary space
  have stored := header.stored.weaken h.saved h.safe
  refine ⟨q,idx,js,after,fresh,⟨home,header.earlier.trans header.bound,?_,⟨k,header.summary⟩,
    cs,f,loc,get,checked⟩,live,paid.trans_le h.cost,?_⟩
  · rw [tree];exact stored
  intro t
  simp [joinFamily,h.step,step]
  rfl

end

end RustM3.Driver
