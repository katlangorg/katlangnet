import Proofs.Driver.SignatureFacts
import Proofs.Driver.RepairSignature
import Proofs.Driver.ReadLevels
import Proofs.Driver.PatternScope

/-! The production signature check reports collector and meta defects in grammar order. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {v z : Reader}

variable {ps : List Pat} {data : List (List Pat)}

variable {id n : Usize} {m : Parser} {h : Head} {b : Point} {loc : source.Span}

/-- Result of signature checking before the body is read. A damaged
head can contribute to the family kind but cannot become the arity
baseline or suppress a valid head as a duplicate. -/
structure SignatureStep (w : SourceFile) (r : Mask) (m : Parser) (p : Point)
    (id : Usize) (loc : source.Span) (ps : List Pat) (u : raw.Tree) (v : Reader)
    (a : Point) (f : Facts) (k : catalog.Key) : Prop where
  run : ∀ stack, Parser.signature {m with stack := stack} w.text id loc =
    .ok ((f,k),{m with tree := u,input := v,stack := stack})
  sweep : Swept m.tree id.val u
  stored : Levels u id.val (levelsOf (finalParams w.s ps))
  reader : At w r m.tree a v
  read : Read w (checkedHead w.s loc ps) p a (finalParams w.s ps)
  same : a.index = p.index
  motion : Motion p a 2
  increase : p.errors ≤ a.errors
  facts : CheckedFacts w.s (finalParams w.s ps) f k (p.errors = a.errors)

set_option maxHeartbeats 1400000 in
theorem signatureStep (atStart : At w r m.tree p m.input)
    (numbers : m.numbers = w.initial.numbers)
    (lists : Levels m.tree id.val (levelsOf ps))
    (endLevel : m.tree.patterns.val.length = id.val + (levelsOf ps).length)
    (ordered : InOrder w a b ps) (loc : source.Span)
    (room : pieces ps + 1 ≤ Usize.max) (space : Space w p 2) :
    ∃ u v q f k, SignatureStep w r m p id loc ps u v q f k := by
  obtain ⟨n,h,u,count,run,changes,levels,ok⟩ := readHead lists endLevel ordered room
  obtain ⟨q,y,checked,ready,read,eq,errors,move⟩ :=
    collectorIssue atStart loc ok (by unfold Space at *;omega)
  have reduced (stack : Stack) : Parser.signature {m with stack := stack} w.text id loc =
      (do
        if h.bad_meta && h.facts.ordinary then
          let r ← Reader.error y .InvalidMeta loc
          let (n,b,l,s,p,g) ← Parser.signature_loop1 u id
          pure (({h.facts with «meta» := false},h.shape),
            {m with input := r,tree := ⟨n,b,l,s,p,g⟩,stack := stack})
        else pure ((h.facts,h.shape),{m with input := y,tree := u,stack := stack}) : Result _) := by
    rw [Parser.signature,count,bind_ok,(Examined.empty w.s id n).1,bind_ok,numbers,run,bind_ok,←numbers]
    let keep := fun z => Result.ok ((h.facts,h.shape),{m with input := z,tree := u,stack := stack})
    let erase := fun z => do
      let r ← Reader.error z .InvalidMeta loc
      let (n,b,l,s,p,g) ← Parser.signature_loop1 u id
      Result.ok (({h.facts with «meta» := false},h.shape),
        {m with input := r,tree := ⟨n,b,l,s,p,g⟩,stack := stack})
    change (collectorError m.input loc h >>= fun z =>
      if h.bad_meta then (if h.facts.ordinary then erase z else keep z) else keep z) = _
    rw [checked,bind_tc_ok]
    cases h.bad_meta <;> cases h.facts.ordinary <;> rfl
  rw [ok.remove] at reduced
  cases remove : removeMeta w.s ps with
  | false =>
    rw [remove] at reduced
    refine ⟨u,y,q,h.facts,h.shape,reduced,changes,?_,ready,?_,eq,move.weaken (by decide),errors,?_⟩
    · unfold finalParams;rw [remove];exact levels
    · rw [splitChecks]
      apply read.seq
      unfold afterCollectors finalParams
      dsimp only
      rw [remove,ite_eq_right (by decide)];exact .value _ _
    have data := ok.finished (clean := p.errors = q.errors) (fun _ => remove)
    rwa [finalFacts,remove,ite_eq_right (by decide)] at data
  | true =>
    rw [remove] at reduced
    obtain ⟨d,clear,more,rest⟩ := clearHead levels (changes.height.trans endLevel)
    obtain ⟨notes,errorRun,after⟩ := ready.issue (move.space space (by decide)) .InvalidMeta loc
    have increase : p.errors < (said q (Grammar.report .InvalidMeta loc)).errors := by
      simp only [Point.errors,said,List.countP_append]
      exact Nat.lt_succ_of_le errors
    refine ⟨d,_,_,{h.facts with «meta» := false},h.shape,?_,changes.trans more,
      ?_,after,?_,eq,move.trans (Motion.report _ _),increase.le,?_⟩
    · intro stack; simp [reduced,errorRun,clear];rfl
    · unfold finalParams;rw [remove];exact rest
    · rw [splitChecks]
      apply read.seq
      unfold afterCollectors finalParams
      dsimp only
      rw [remove];exact .view (.pass (.value _ _))
    have data := ok.finished (fun h => False.elim (Nat.ne_of_lt increase h))
    rwa [finalFacts,remove,ite_eq_left rfl] at data

end

/-! The level sweep closes only the fresh pattern interval. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p : Point}

variable {x : Pat} {i : Nat}

variable {m q : Parser}

theorem Swept.keep (s : Swept q.tree m.tree.patterns.val.length u) (r : Mask) :
    Holds q.tree (writable r m q) u := by
  rw [s.form]
  refine ⟨fun _ _ h => h,fun _ _ h _ => h,fun _ _ h _ => h,fun _ _ h _ => h,?_,fun _ _ h _ => h⟩
  intro i x get free
  exact s.before get (Nat.lt_of_not_ge (fun ge =>
    free (.inr ⟨i,rfl,ge,(List.getElem?_eq_some_iff.mp get).choose⟩)))

theorem Swept.close (s : Swept q.tree m.tree.patterns.val.length u)
    (live : Live w (writable r m q) p q) :
    Live w r p {q with tree := u} := by
  apply live.transport (s.keep r) (fun _ _ h => .inl h) (by rw [s.form])
  intro k active
  have allocated := live.ownedSlots k (.inl active)
  rw [s.form]
  cases k <;> first | exact allocated | simp only [existsAt,s.height];exact allocated

theorem Swept.base (s : Swept q.tree m.tree.patterns.val.length u)
    (prior : Base m q) : Base m {q with tree := u} := by
  rw [s.form]
  refine ⟨⟨prior.nodes,prior.bundles,prior.links,prior.bodies,?_,prior.groups⟩,prior.tables,prior.families⟩
  apply fullVector
  intro i x get
  exact s.before (prior.patterns get) (List.getElem?_eq_some_iff.mp get).choose

theorem Swept.cost (s : Swept q.tree i u) (p : Point) :
    bill {q with tree := u} p = bill q p := by
  rw [s.form]
  simp only [bill,s.height]

end

/-! Closing a freshly allocated parameter interval preserves each previously published observation. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {v : Reader}

variable {ps : List Pat} {i : Nat}

variable {m q : Parser} {b c : Point} {id : source.Span} {f : Facts} {k : catalog.Key}
  {xs : List Action}

structure HeadReady (w : SourceFile) (r : Mask) (m : Parser) (p : Point)
    (q : Parser) (a : Point) (ps : List Pat) (f : Facts) (k : catalog.Key) (clean : Prop) : Prop
    extends Trip w r m p q a where
  stored : Saved r q.tree (.level (Arena.fresh m.tree.patterns)) (.patterns ps)
  facts : CheckedFacts w.s ps f k clean
  paid : Paid m p q a 61 (pieces ps)

theorem NewLevel.prepare (step : NewLevel w r m p q a ps)
    (live : Live w r p m)
    (input : At w (writable r m q) q.tree b v)
    (toClose : Motion a b 2) (id : source.Span)
    (allows : Allows w m p xs 61) :
    ∃ u v' c f k,
      (∀ stack, Parser.signature {q with input := v,stack := stack} w.text (Arena.fresh m.tree.patterns) id =
        .ok ((f,k),{q with input := v',tree := u,stack := stack})) ∧
      Read w (checkedHead w.s id ps) b c (finalParams w.s ps) ∧ c.index = b.index ∧ b.errors ≤ c.errors ∧
      HeadReady w r m p {q with input := v',tree := u} c (finalParams w.s ps) f k
        (b.errors = c.errors) := by
  let root := Arena.fresh m.tree.patterns
  have eq : root.val = m.tree.patterns.val.length := Arena.index _
  have extent : q.tree.patterns.val.length = root.val + (levelsOf ps).length := by
    rw [eq,step.size,levelsOf,List.length_cons];omega
  have fit : Allows w q a xs (pieces ps+4) := by
    exact allows.after step.paid step.toTrip.forward step.limit (by omega)
  have room : pieces ps + 1 ≤ Usize.max := by unfold Allows at fit;omega
  have keep : Space w b 2 := toClose.space (fit.space (k := 4) (by omega)) le_rfl
  obtain ⟨u,v',c,f,k,done⟩ := signatureStep (m := {q with input := v}) (id := root)
    input step.numbers (by rw [eq];exact step.stored) extent step.ordered id room keep
  have sweep : Swept q.tree m.tree.patterns.val.length u := by rw [←eq];exact done.sweep
  have advance := toClose.trans done.motion
  have current := step.toLive.reading done.reader advance.holes advance.assignments
  have right : Live w r c {q with input := v',tree := u} :=
    Swept.close (m := m) (q := {q with input := v'}) sweep current
  refine ⟨u,v',c,f,k,done.run,done.read,done.same,done.increase,
    ⟨right,{sweep.base step.toBase with },step.progress.trans advance.progress,
      step.filled.trans advance.filled,advance.opens.trans step.opensBack,
      advance.level.trans step.depthBack⟩,?_,done.facts,?_⟩
  · apply Levels.saved done.stored
    intro i active
    rw [Arena.index]
    exact live.ownedSlots _ active
  have prior := step.paid
  have cost := advance.bill q
  have progress := advance.forward
  have value : bill {q with input := v',tree := u} c = bill q c := sweep.cost c
  unfold Paid at *
  rw [value,finalPieces]
  omega

end

end RustM3.Driver
