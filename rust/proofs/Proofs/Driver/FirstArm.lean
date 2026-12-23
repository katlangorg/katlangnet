import Proofs.Driver.InsertArm

/-! Facts held while comparing a new head against the earlier group. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {z : Reader}

variable {s : Source} {g : Group} {idx : Usize} {m : Parser}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {act : Judgement Items}

variable {id : source.Span}

variable {first : Usize}
variable {fact : signatures.Facts}
variable {arms : List Syntax.Arm} {cs : raw.Clauses} {f : Family} {tag : Bool}
  {head' : Syntax.Head}

variable {c : raw.Clause}

def allArms (arms : List Syntax.Arm) (h : Syntax.Head) (body : Syntax.Scope) :=
  arms++[.mk h body]

structure Growing (w : SourceFile) (r : Mask) (m : Parser) (idx : raw.Group) (cs : raw.Clauses)
    (f : Family) (arms : List Syntax.Arm) (tag : Bool) (c : raw.Clause)
    (fact : signatures.Facts) (head : Syntax.Head) (body : Syntax.Scope)
    (line : Usize) (id : source.Span) : Prop where
  open' : r (.group idx)
  stored : (Fragment.setGroup m.tree idx cs).groups.val[idx.val]? = some cs
  first : ∃ a, (allArms arms head body)[0]? = some a ∧ (Grammar.armHead a).nameSpan = id
  entry : Field w.s r m.tree c fact (.mk head body)
  number : line.val = lineOf w.s head.nameSpan
  written : cs.public = tag
  kind : cs.grouping = .Conditional
  marker : cs.marker = tagAt (allArms arms head body)
  fields : Fields w.s r m.tree cs.branches.val f.facts.val (allArms arms head body)
  keys : ArmKeys w.s f.keys (allArms arms head body)
  leader : Covers w.s r m.tree (covering w.s arms) f.catch

def Accepted (w : SourceFile) (r : Mask) (m : Parser) (idx : raw.Group) (cs : raw.Clauses)
    (arms : List Syntax.Arm) (tag : Bool) (p : Point) (op : Parser → Result Parser)
    (act : Judgement Unit) :=
  ∃ f z a, (∀ t, op {m with stack := t} = .ok (installArm {m with stack := t} idx cs f z)) ∧
    Read w act p a () ∧ At w r m.tree a z ∧ Motion p a 1 ∧ Assembled w.s r m.tree cs f arms tag

variable {line : Usize}

theorem Growing.seal (g : Growing w r m idx cs f arms tag c fact head' body line id)
    (reference : Reference (allArms arms head' body) f.reference)
    (ok : Covers w.s r m.tree (covering w.s (allArms arms head' body)) f.catch) :
    Assembled w.s r m.tree cs f (allArms arms head' body) tag :=
  ⟨g.written,g.kind,g.marker,g.fields,g.keys,reference,ok⟩

theorem Growing.record (g : Growing w r m idx cs f arms tag c fact head' body line id)
    (base : Option Usize) :
    Growing w r m idx cs {f with reference := base} arms tag c fact head' body line id :=
  ⟨g.open',g.stored,g.first,g.entry,g.number,g.written,g.kind,g.marker,g.fields,g.keys,g.leader⟩

end

/-! A clean head may establish the first catch-all of the reference arity. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {s : Source} {g : Group} {more : List Group} {idx : Usize} {m q : Parser}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {fact : signatures.Facts}
variable {arms : List Syntax.Arm} {cs : raw.Clauses} {f : Family} {old : Option Group}
  {tag : Bool} {head' : Syntax.Head}

variable {c : raw.Clause} {prev : Option (raw.Patterns × Usize)}

variable {line : Usize} {op op' : Parser → Result Parser} {rule : Judgement Unit}

theorem Accepted.before (ok : Accepted w r m idx cs arms tag p op rule)
    (match' : ∀ stack, op' {m with stack := stack} = op {m with stack := stack}) :
    Accepted w r m idx cs arms tag p op' rule := by
  obtain ⟨f,z,a,run,read,valid,move,summary⟩ := ok
  exact ⟨f,z,a,fun t => (match' t).trans (run t),read,valid,move,summary⟩

theorem Accepted.same (h : At w r m.tree p v)
    (ready : Assembled w.s r m.tree cs f arms tag)
    (run : ∀ stack, op {m with stack := stack} =
      .ok (installArm {m with stack := stack} idx cs f v)) :
    Accepted w r m idx cs arms tag p op (pure ()) :=
  ⟨_,_,_,run,.value _ _,h,(Motion.stay _).weaken (by decide),ready⟩

theorem Growing.becomes
    (g : Growing w r m idx cs f arms tag c fact head' body line id)
    (reference : Reference (allArms arms head' body) f.reference)
    (ok : Covers w.s r m.tree (covering w.s (allArms arms head' body)) prev) :
    Assembled w.s r m.tree cs {f with «catch» := prev} (allArms arms head' body) tag :=
  ⟨g.written,g.kind,g.marker,g.fields,g.keys,reference,ok⟩

theorem Growing.literal
    (g : Growing w r m idx cs f arms tag c fact head' body line id)
    (h : At w r m.tree p v)
    (good : head'.recovered = false)
    (reference : Reference (allArms arms head' body) f.reference)
    (more : covering w.s (allArms arms head' body) =
      (covering w.s arms).or (if catchAll w.s head'.parameters then some (.mk head' body) else none))
    (no : covering w.s arms = none) :
    Accepted w r m idx cs (allArms arms head' body) tag p
      (fun q => reachCheck q idx cs f v c fact line)
      (reportCover w.s id head' (covering w.s arms)) := by
  have lacking : f.catch = none := by
    have old := g.leader
    rw [no] at old
    generalize f.catch = prev at old ⊢
    cases old;rfl
  obtain ⟨_,summary⟩ := g.entry.summary
  have eq : fact.catch_all = catchAll w.s head'.parameters := summary.covers good
  rw [no] at more ⊢
  cases cover : catchAll w.s head'.parameters with
  | false =>
    apply Accepted.same h (g.seal reference ?_)
    · intro t;simp [reachCheck,lacking,eq,cover]
    rw [more,lacking,cover]
    exact .none
  | true =>
    apply Accepted.same h (g.becomes (prev := some (c.parameters,line)) reference ?_)
    · intro t;simp [reachCheck,lacking,eq,cover]
    rw [more,cover]
    exact .some g.entry.parameters g.number

end

/-! The unreachable warning uses the earlier binder list and exact source line. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {x : Pat} {i : Nat}

variable {s : Source} {g : Group} {more : List Group} {idx : Usize} {b : Syntax.Arm}
  {m q : Parser}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {first : Usize}
variable {fact : signatures.Facts}
variable {arms : List Syntax.Arm} {cs : raw.Clauses} {f : Family} {tag : Bool}
  {head' : Syntax.Head}

variable {c : raw.Clause} {prev : Option (raw.Patterns × Usize)}

variable {line : Usize}

theorem keptLeader (h : Covers s r t (some b) prev) :
    ∃ (id : raw.Patterns) (line : Usize), prev = some (id,line) ∧
      Saved r t (.level id) (.patterns (Grammar.armHead b).parameters) ∧
      line.val = lineOf s (Grammar.armHead b).nameSpan := by
  cases h with
  | some saved line => exact ⟨_,_,rfl,saved,line⟩

theorem Growing.warn
    (g : Growing w r m idx cs f arms tag c fact head' body line id)
    (h : At w r m.tree p v) (room : Space w p)
    (reference : Reference (allArms arms head' body) f.reference)
    (more : covering w.s (allArms arms head' body) =
      (covering w.s arms).or (if catchAll w.s head'.parameters then some (.mk head' body) else none))
    (earlier : covering w.s arms = some b) :
    Accepted w r m idx cs (allArms arms head' body) tag p
      (fun q => reachCheck q idx cs f v c fact line)
      (reportCover w.s id head' (covering w.s arms)) := by
  have leader := g.leader
  have closed := g.seal reference (by rw [more,earlier];rw [earlier] at leader;exact leader)
  rw [earlier] at leader ⊢
  obtain ⟨params,ln,get,saved,number⟩ := keptLeader leader
  obtain ⟨a,pos,identifier⟩ := g.first
  obtain ⟨x,_,xy,_,initial⟩ := g.fields.nth pos
  have br := readBranch (i := 0#usize) g.stored xy
  have note : Stable r m.tree (fun u => Refers u (.Unreachable id params ln)
      (.unreachable id (Grammar.armHead b).parameters ln.val)) :=
    fun _ hold => .unreachable (saved hold)
  obtain ⟨_,run,after⟩ := h.warning room head'.headSpan note rfl
  refine ⟨_,_,_,?_,?_,after,Motion.report _ _,closed⟩
  · intro t
    have name' : x.name = id := initial.name.trans identifier
    have span : c.head = head'.headSpan := g.entry.headSite
    simp [reachCheck,get,br,name',span,run]
  rw [reportCover,←number]
  exact emit _ _ _ _ _

end

/-! The first intact head fixes the reference arity, including after any damaged prefix. -/

section

variable {a : Point}

variable {i : Nat}

variable {s : Source}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {first : Usize}

variable {arms : List Syntax.Arm} {old : Option Group} {head' : Syntax.Head}

variable {ref : Usize}

variable {count : Usize}

def compareArms (s : Source) (arms : List Syntax.Arm) (base : Syntax.Arm)
    (id : source.Span) (head : Syntax.Head) : Judgement Unit :=
  if head.parameters.length != (Grammar.armHead base).parameters.length then pure ()
  else reportCover s id head (covering s arms)

structure IntactAppend (s : Source) (arms : List Syntax.Arm) (head : Syntax.Head) (body : Syntax.Scope)
    (id : source.Span) (ref : Usize) (base : Syntax.Arm) : Prop where
  good : head.recovered = false
  different : presentIn s head.parameters arms = false
  read : reportArm s id arms head = compareArms s arms base id head
  atRef : Reference (allArms arms head body) (some ref)
  stored : (allArms arms head body)[ref.val]? = some base
  cover : covering s (allArms arms head body) = (covering s arms).or
    (if qualifies s (Grammar.armHead base).parameters.length arms head then some (.mk head body) else none)

theorem intactMore {current : Option Usize} (old : Reference arms current)
    (good : head'.recovered = false) (distinct : presentIn s head'.parameters arms = false)
    (pos : count.val = arms.length) (id : source.Span) (body : Syntax.Scope) :
    ∃ base, IntactAppend s arms head' body id (current.getD count) base := by
  cases current with
  | none =>
    obtain ⟨after,hit⟩ := old.first (body := body) good pos
    refine ⟨.mk head' body,good,distinct,?_,after,?_,?_⟩
    · simp [reportArm,good,distinct,old.noneHere,compareArms,Grammar.armHead,
        covering,reportCover]
    · unfold baseArm at hit
      rw [after.1] at hit
      exact hit
    unfold allArms
    rw [coverFirst s old good pos]
    simp [covering,old.noneHere,qualifies,Grammar.armHead,good,distinct]
  | some i =>
    obtain ⟨eq,lt⟩ := old
    have old : Reference arms (some i) := ⟨eq,lt⟩
    let a := arms[i.val]
    have hit : baseArm arms = some a := by rw [baseArm,eq,List.getElem?_eq_getElem lt]
    obtain ⟨after,kept⟩ := old.kept [.mk head' body]
    refine ⟨a,good,distinct,?_,after,?_,coverMore _ old hit⟩
    · simp [reportArm,good,distinct,hit,compareArms]
    rw [hit] at kept
    unfold baseArm at kept
    rw [after.1] at kept
    exact kept

end

end RustM3.Driver
