import Proofs.Driver.UseFamily

/-! Match-equivalence registration depends only on the written intact head. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {t : raw.Tree}

variable {ps qs : List Pat} {i : Nat}

variable {s : Source} {idx : Usize} {word : Word} {b : Syntax.Arm} {m : Parser}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {k : catalog.Key} {fact : signatures.Facts}
variable {arms : List Syntax.Arm} {f : Family} {bad fresh : Bool}

/-- Only complete heads participate in match-equivalence tests. The
result precedes the body, so this statement quantifies over every
possible end position and every eventual raw body. -/
def Insertion (s : Source) (f : Family) (arms : List Syntax.Arm)
    (ps : List Pat) (bad fresh : Bool) : Prop :=
  (bad = false → fresh = !presentIn s ps arms) ∧
  ∀ (head : Syntax.Head) (body : Syntax.Scope), head.recovered = bad → head.parameters = ps →
    ArmKeys s f.keys (arms++[.mk head body])

theorem insertKey (get : m.declarations.families.val[idx.val]? = some f)
    (c : ArmKeys s f.keys arms)
    (summary : CheckedFacts s ps fact k (bad = false))
    (room : arms.length < Usize.max) :
    ∃ f' fresh, (∀ t, saveKey {m with stack := t} idx k bad = .ok
        ({m with stack := t,declarations := Fragment.setFamily m.declarations idx f'},fresh)) ∧
      {f' with keys := f.keys} = f ∧ Insertion s f' arms ps bad fresh := by
  cases bad with
  | true =>
    exact ⟨f,true,by simp [saveKey,Fragment.setFamily,writtenBack get],rfl,by simp,
      fun _ _ recovered _ => c.ignore recovered⟩
  | false =>
    let head : Syntax.Head := ⟨ps,(s.word 0).span,(s.word 0).span,(s.word 0).span,false,false,none⟩
    obtain ⟨i,tab,install,keys⟩ :=
      c.add (head := head) rfl (summary.code rfl) room (.mk [] [] [] false)
    refine ⟨{f with keys := tab},!presentIn s ps arms,?_,rfl,fun _ => rfl,?_⟩
    · intro t
      simp [saveKey,Fragment.lookupFamily get,install,head]
    intro h b good eq
    refine ⟨keys.index,by simpa using keys.size,?_⟩
    intro qs k' code
    rw [keys.matchesQuery code]
    simp [presentIn,Grammar.armHead,head,good,eq]
    exact or_congr Iff.rfl decide_eq_true_iff

end

/-! Installing a key protects earlier syntax and all other groups. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point}

variable {ps : List Pat}

variable {s : Source} {idx : Usize} {ids : List raw.Group} {names : ByName} {m q : Parser}
  {zone : Zone} {items : Items}

open Machine (Steps dispatch)

variable {act : Judgement Items}

variable {id loc : source.Span}

variable {k : catalog.Key} {fact : signatures.Facts}
variable {arms : List Syntax.Arm} {cs : raw.Clauses} {f : Family} {tag bad fresh : Bool}

structure Keyed (s : Source) (r : Mask) (t : raw.Tree) (cs : raw.Clauses)
    (f : Family) (arms : List Syntax.Arm) (tag : Bool) (ps : List Pat) (bad fresh : Bool) : Prop where
  written : cs.public = tag
  kind : cs.grouping = .Conditional
  marker : cs.marker = tagAt arms
  stored : Fields s r t cs.branches.val f.facts.val arms
  keys : Insertion s f arms ps bad fresh
  reference : Reference arms f.reference
  leader : Covers s r t (covering s arms) f.catch

theorem Keyed.after (h : Keyed s r t cs f arms tag ps bad fresh) (keep : Holds t r u) :
    Keyed s r u cs f arms tag ps bad fresh :=
  ⟨h.written,h.kind,h.marker,h.stored.weaken keep (Preserves.refl _ _),h.keys,
    h.reference,h.leader.weaken keep (Preserves.refl _ _)⟩

theorem changeKey {f' : Family} (h : Assembled s r t cs f arms tag)
    (same : {f' with keys := f.keys} = f)
    (update : Insertion s f' arms ps bad fresh) : Keyed s r t cs f' arms tag ps bad fresh := by
  cases f;cases f';cases same
  exact ⟨h.written,h.kind,h.marker,h.stored,update,h.reference,h.leader⟩

theorem insertSlot (h : Assembly w.s (zone.activeMask ids) m idx arms tag)
    (home : Home w zone m items ids names idx id)
    (live : Live w (zone.activeMask ids) p m)
    (summary : CheckedFacts w.s ps fact k (bad = false))
    (room : arms.length < Usize.max) :
    ∃ q fresh cs f,
      (∀ t, saveKey {m with stack := t} idx k bad = .ok ({q with stack := t},fresh)) ∧
      Home w zone q items ids names idx id ∧ Live w (zone.activeMask ids) p q ∧
      q.tree = m.tree ∧ bill q p = bill m p ∧
      q.tree.groups.val[idx.val]? = some cs ∧ q.declarations.families.val[idx.val]? = some f ∧
      Keyed w.s (zone.activeMask ids) q.tree cs f arms tag ps bad fresh := by
  obtain ⟨cs,f,loc,get,group⟩ := h
  obtain ⟨f',fresh,step,eq,update⟩ := insertKey get group.keys summary room
  have act := zone.inScope home.own
  have same : Fragment.setGroup m.tree idx cs = m.tree := by
    simp [Fragment.setGroup,writtenBack loc]
  refine ⟨patchGroup m idx cs f',fresh,cs,f',?_,home.patch _ _,
    patchLive live act loc group.kind _,same,patchBill _ _ _ _ _,Arena.written loc _,
    Arena.written get _,(changeKey group eq update).after (alteredGroup _ _ _ act)⟩
  intro t
  rw [step]
  simp [patchGroup,same]

end

/-! Order of visibility, duplicate and reachability checks for an optional prior family. -/

section

variable {a : Point}

variable {s : Source} {g : Group}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {first : Usize}

variable {arms : List Syntax.Arm} {old : Option Group} {fresh : Bool}

/-- For an existing family the rule compares against its first name
site. For a fresh family the site is immaterial, since there can be no
earlier catch-all. -/
def firstSite (old : Option Group) (h : Syntax.Head) :=
  match old with
  | none => h.nameSpan
  | some g => g.id

def reportCover (s : Source) (id : source.Span) (h : Syntax.Head) :
    Option Syntax.Arm → Judgement Unit
  | none => pure ()
  | some a =>
    let other := Grammar.armHead a
    tell (.unreachable id other.parameters (lineOf s other.nameSpan)) h.headSpan .Warning

def reportArm (s : Source) (id : source.Span) (arms : List Syntax.Arm) (h : Syntax.Head) :
    Judgement Unit := do
  if h.recovered then return ()
  if presentIn s h.parameters arms then
    issue (.DuplicateBranch h.nameSpan) h.whole
    return ()
  let some base := baseArm arms | return ()
  if h.parameters.length != (Grammar.armHead base).parameters.length then return ()
  reportCover s id h (covering s arms)

def priorChecks (s : Source) (old : Option Group) (h : Syntax.Head) : Judgement Unit :=
  match old with
  | none => pure ()
  | some g => checkArm s g h

theorem acrossGroup (s : Source) (old : Option Group) (h : Syntax.Head) :
    priorChecks s old h = (do
      maybeIssue (oldPublic h.isPublic old != h.isPublic)
        (.Visibility h.nameSpan) h.nameSpan (by trivial)
      reportArm s (firstSite old h) (oldArms old) h) := by
  cases old with
  | none =>
    simp [priorChecks,oldPublic,maybeIssue,seqValue,reportArm,oldArms,presentIn,baseArm,baseAt]
  | some g =>
    have baseline : g.arms[g.baseline]? = baseArm g.arms := rfl
    simp only [priorChecks,oldPublic,oldArms,firstSite,checkArm,maybeIssue,reportArm,
      Group.present,baseline]
    cases good : baseArm g.arms with
    | none => split <;> rename_i cut <;> simp only [cut,↓reduceIte] <;> rfl
    | some a =>
      simp only [covering,good,Option.bind_some,Group.catch]
      cases firstCover s (Grammar.armHead a).parameters.length [] g.arms <;>
        split <;> rename_i cut <;> simp only [cut,↓reduceIte] <;> rfl

end

/-! The generated clause exits share the same two independent appends. -/

section

variable {r : Mask} {t : raw.Tree} {a : Point} {v z : Reader}

variable {s : Source} {idx : Usize} {b : Syntax.Arm} {m : Parser} {xs : List Action}

open Machine (Steps dispatch)

variable {first : Usize}
variable {fact : signatures.Facts}
variable {arms : List Syntax.Arm} {cs : raw.Clauses} {f : Family} {fresh : Bool}

variable {ref : Usize} {c : raw.Clause}

def installArm (m : Parser) (idx : raw.Group) (cs : raw.Clauses) (f : Family) (v : Reader) :=
  patchGroup {m with input := v} idx cs f

def reachCheck (m : Parser) (idx : raw.Group) (cs : raw.Clauses) (f : Family) (v : Reader)
    (c : raw.Clause) (fact : signatures.Facts) (line : Usize) : Result Parser := do
  match f.catch with
  | none =>
    if fact.catch_all then
      .ok (installArm m idx cs {f with «catch» := some (c.parameters,line)} v)
    else .ok (installArm m idx cs f v)
  | some (params,ln) =>
    let first ← Tree.branch (Fragment.setGroup m.tree idx cs) idx 0#usize
    let r ← Reader.warn v (.Unreachable first.name params ln) c.head
    .ok (installArm m idx cs f r)

def arityCheck (m : Parser) (idx : raw.Group) (cs : raw.Clauses) (f : Family) (v : Reader)
    (c : raw.Clause) (fact : signatures.Facts) (line ref : Usize) : Result Parser := do
  let t := Fragment.setGroup m.tree idx cs
  let initial ← Tree.branch t idx ref
  let a ← raw.Tree.arity t initial.parameters
  let b ← raw.Tree.arity t c.parameters
  if a != b then .ok (installArm m idx cs f v)
  else reachCheck m idx cs f v c fact line

def commitArm (m : Parser) (idx : raw.Group) (cs : raw.Clauses) (f : Family) (v : Reader)
    (c : raw.Clause) (fact : signatures.Facts) (line count : Usize)
    (fresh : Bool) : Result Parser := do
  if c.recovered then .ok (installArm m idx cs f v)
  else
    let (a,b) ← (match f.reference with
      | none => Result.ok (count,count)
      | some r => .ok (r,r))
    let fixed := {f with reference := some a}
    if fresh then arityCheck m idx cs fixed v c fact line b
    else
      let z ← Reader.error v (.DuplicateBranch c.name) c.extent
      .ok (installArm m idx cs fixed z)

theorem Fields.snoc {xs fs} (h : Fields s r t xs fs arms)
    (recent : Field s r t c fact b) :
    Fields s r t (xs++[c]) (fs++[fact]) (arms++[b]) := by
  induction h with
  | nil => exact .cons recent .nil
  | cons h _ ih => exact .cons h ih

theorem Field.headSite (h : Field s r t c fact b) : c.head = (Grammar.armHead b).headSpan :=
  (congrArg Syntax.Head.headSpan h.header).symm

end

end RustM3.Driver
