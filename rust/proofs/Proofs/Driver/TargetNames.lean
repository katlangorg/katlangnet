import Proofs.Driver.WrittenTargets

/-! Extend a scope table while keeping the original assignment slot immutable. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.assignments

section

variable {w : SourceFile} {p a : Point} {v : Reader}

variable {s : Source} {ids : List raw.Group} {names : ByName} {m q : Parser} {zone : Zone}
  {items : Items}

variable {next : Items}

open Machine (Steps dispatch)

variable {bs : List raw.Binding} {a' : raw.Binding} {k : raw.Patterns} {d e : Point}

variable {n : Usize} {prior : List raw.Binding}

variable {cat : catalog.Catalog}

def addAnswer (q : Parser) (stack : Stack) (late : List Word) :=
  Result.ok (q.input,q.tree,q.numbers,q.declarations,stack,q.result,uniqueNames late)

structure AddedTargets (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (k : raw.Patterns)
    (items : Items) (ids : List raw.Group) (names : ByName) (cat : catalog.Catalog)
    (n : Usize) (prior bs : List raw.Binding) (q : Parser) : Prop where
  live : Live w (zone.activeMask ids) (logged p (moreClashes w.s items prior bs)) q
  active : Awaiting w zone q items ids names (assignedWords w.s (prior++bs))
  tree : q.tree = m.tree
  run : ∀ stack, addTo w zone k {m with stack := stack} cat (assignedWords w.s prior) n =
    addAnswer q stack (assignedWords w.s (prior++bs))
  cost : bill q (logged p (moreClashes w.s items prior bs)) ≤ bill m p+bs.length

theorem addedDone
    (live : Live w (zone.activeMask ids) p m)
    (active : Awaiting w zone m items ids names (assignedWords w.s prior))
    (stored : NamesAt m.tree k prior) (cat : catalog.Catalog) (pos : n.val = prior.length) :
    AddedTargets w zone m p k items ids names cat n prior [] m := by
  obtain ⟨len,arity,e⟩ := stored.arity
  have none : logged p (moreClashes w.s items prior []) = p := by simp [logged,moreClashes,writtenNames]
  refine ⟨none.symm ▸ live,by simpa using active,rfl,?_,by rw [none];simp⟩
  intro stack
  unfold addTo
  rw [Parser.add_targets_loop]
  simp [arity,pos,e,addAnswer]

theorem acceptTarget
    (live : Live w (zone.activeMask ids) p m)
    (active : Awaiting w zone m items ids names (assignedWords w.s prior))
    (inside : insideText w a')
    (stored : NamesAt m.tree k (prior++a'::bs))
    (catalogued : KnownNames cat (assignedWords w.s prior))
    (pos : n.val = prior.length)
    (room : Space w p) (space : limitFor items.declarations items.groups + prior.length < Usize.max) :
    let a := logged p (targetClash w.s items (assignedWords w.s prior) a'.name)
    ∃ q next, Live w (zone.activeMask ids) a q ∧
      Awaiting w zone q items ids names (assignedWords w.s (prior++[a'])) ∧
      KnownNames next (assignedWords w.s (prior++[a'])) ∧ q.tree = m.tree ∧
      bill q a ≤ bill m p+1 ∧
      (∀ stack, addTo w zone k {m with stack := stack} cat (assignedWords w.s prior) n =
        addTo w zone k {q with stack := stack} next (assignedWords w.s (prior++[a'])) (Layout.inc n)) := by
  let late := assignedWords w.s prior
  let a := logged p (targetClash w.s items late a'.name)
  obtain ⟨len,arity,e⟩ := stored.arity
  have lt : n.val < len.val := by simp [e,pos]
  obtain ⟨st,at',order,dir⟩ := active.active
  obtain ⟨key,addr,d',back,held⟩ := lookupSlot dir at' inside.1 inside.2 (by rwa [assignedSize])
  obtain ⟨uid,next,fresh,enter,exactFlag,after⟩ := catalogued.put held.key inside.1 inside.2
    (by rw [assignedSize];omega)
  obtain ⟨v,report,ok⟩ := inputConflict live.toAt room late items a'.name
  obtain ⟨tab,place,reg,kept⟩ := held.published
  let d := back (filledSymbol w.s items.declarations late names a'.name)
  let q := {m with input := v,declarations := d}
  have write : TableWrite m.declarations zone.table d := held.touched _
  have plus : assignedWords w.s (prior++[a']) = late++[w.s.spelling a'.name] := assignedAppend _ _ _
  have step : Motion p a 1 := logMotion _ (by unfold targetClash;split <;> simp)
  have read : Live w (zone.activeMask ids) a {m with input := v} := live.reading ok rfl rfl
  refine ⟨q,next,TableWrite.live (m := {m with input := v}) write read,?_,by rw [plus];exact after,rfl,?_,?_⟩
  · have work := (active.grow (q := {m with input := v}) {(Base.refl m) with }).toWork
    refine ⟨work.table write,active.aligned,tab,place,by rw [kept,order],?_⟩
    rw [plus,List.length_append,List.length_singleton,←List.append_assoc,←Nat.add_assoc]
    exact reg
  · have price : bill q a = bill m a := write.cost a
    exact price.le.trans (step.bill m)
  intro stack
  rw [plus]
  exact updateTarget active held arity (stored.read (a' := a') (by simp [pos])) lt enter exactFlag report stack

end

/-! Registration visits every target once, in declaration order. -/

section

variable {w : SourceFile} {p : Point}

variable {x : Pat}

variable {s : Source} {more : List Group} {ids : List raw.Group} {names : ByName}
  {b : Syntax.Arm} {m q y : Parser} {zone : Zone} {items : Items}

variable {next : Items}

open Machine (Steps dispatch)

variable {bs : List raw.Binding} {k : raw.Patterns}

variable {n : Usize} {prior : List raw.Binding}

variable {cat : catalog.Catalog}

set_option maxHeartbeats 1300000 in
theorem addBindings
    (live : Live w (zone.activeMask ids) p m)
    (active : Awaiting w zone m items ids names (assignedWords w.s prior))
    (inside : ∀ b ∈ bs, insideText w b)
    (stored : NamesAt m.tree k (prior++bs))
    (catalogued : KnownNames cat (assignedWords w.s prior)) (pos : n.val = prior.length)
    (room : Space w p bs.length)
    (space : limitFor items.declarations items.groups + prior.length + bs.length ≤ Usize.max) :
    ∃ q, AddedTargets w zone m p k items ids names cat n prior bs q := by
  induction bs generalizing m p prior cat n with
  | nil =>
    rw [List.append_nil] at stored
    exact ⟨_,addedDone live active stored cat pos⟩
  | cons b bs ih =>
    rw [List.length_cons] at room space
    obtain ⟨q,next,ok,more,after,same,cost,step⟩ :=
      acceptTarget live active (inside b List.mem_cons_self) stored catalogued pos
        (by unfold Space at *;omega) (by omega)
    have inc := Layout.inc_val n (by omega)
    let msg := targetClash w.s items (assignedWords w.s prior) b.name
    have cap : msg.length ≤ 1 := by unfold msg targetClash;split <;> simp
    have tail : NamesAt q.tree k ((prior++[b])++bs) := by
      rw [same,List.append_assoc,List.singleton_append];exact stored
    obtain ⟨y,h⟩ := ih ok more (fun x mem => inside x (List.mem_cons_of_mem _ mem)) tail after
      (n := Layout.inc n) (by simp [inc,pos]) ((logMotion _ cap).space room (by omega))
      (by simp;omega)
    have state : logged p (moreClashes w.s items prior (b::bs)) =
        logged (logged p msg) (moreClashes w.s items (prior++[b]) bs) := by
      rw [clashCons,logMore]
    refine ⟨y,?_,?_,h.tree.trans same,?_,?_⟩
    · rw [state];exact h.live
    · simpa only [List.append_assoc,List.singleton_append] using h.active
    · intro stack
      rw [step]
      simpa only [List.append_assoc,List.singleton_append] using h.run stack
    rw [state,List.length_cons]
    have paid : bill q (logged p msg) ≤ bill m p+1 := cost
    have done : bill y (logged (logged p msg) (moreClashes w.s items (prior++[b]) bs)) ≤
        bill q (logged p msg)+bs.length := h.cost
    omega

end

/-! Remember duplicates within the assignment separately from all earlier declarations. -/

section

variable {w : SourceFile} {p a : Point}

variable {ps : List Pat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {b : Syntax.Arm} {m q : Parser}
  {zone : Zone} {items : Items}

open Machine (Steps dispatch)

variable {bs : List raw.Binding} {k : raw.Patterns}

variable {n : Usize} {prior : List raw.Binding}

structure Listed (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (k : raw.Patterns)
    (items : Items) (ids : List raw.Group) (names : ByName)
    (bs : List raw.Binding) (ps : List Pat) (q : Parser) (a : Point) : Prop where
  live : Live w (zone.activeMask ids) a q
  active : Awaiting w zone q items ids names (immediateNames w.s ps)
  run : ∀ stack, Parser.add_targets {m with stack := stack} w.text zone.table k =
    .ok (decide (immediateNames w.s ps).Nodup,{q with stack := stack})
  step : Read w (Grammar.record (clashes w.s items (ps.filterMap patternName))) p a ()
  tree : q.tree = m.tree
  current : NamesAt q.tree k bs
  cost : bill q a ≤ bill m p+bs.length
  motion : Motion p a bs.length

theorem listAssignment
    (live : Live w (zone.activeMask ids) p m)
    (state : State w zone m items ids names)
    (valid : ∀ b ∈ bs, insideText w b) (stored : NamesAt m.tree k bs)
    (space : Slack w m p (unitsFor items+bs.length)) :
    ∃ q a, Listed w zone m p k items ids names bs (bs.map assignmentPat) q a := by
  obtain ⟨q,h⟩ := addBindings (prior := []) (n := 0#usize) (bs := bs) (k := k)
    live state.awaiting valid stored ⟨_,namedEmpty,le_rfl,fun _ => Iff.rfl⟩ rfl (space.room (by omega))
    (by unfold Slack unitsFor at space;unfold limitFor;simp;omega)
  let a := logged p (moreClashes w.s items [] bs)
  have namesEq : immediateNames w.s (bs.map assignmentPat) = assignedWords w.s bs := by
    rw [immediateNames,assignmentNames];rfl
  refine ⟨q,a,h.live,?_,?_,?_,h.tree,h.tree.symm ▸ stored,h.cost,logMotion _ (clashBound _ _ _ _)⟩
  · rw [namesEq];exact h.active
  · intro stack
    have step := h.run stack
    change Parser.add_targets_loop {m with stack := stack} w.text zone.table k Names.blank true 0#usize =
        .ok (q.input,q.tree,q.numbers,q.declarations,stack,q.result,uniqueNames (assignedWords w.s bs)) at step
    have empty : catalog.Catalog.new = .ok Names.blank := rfl
    simp [Parser.add_targets,empty,step,uniqueNames,namesEq]
  rw [assignmentNames]
  exact logRule _ _ _

end

end RustM3.Driver
