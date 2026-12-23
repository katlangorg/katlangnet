import Proofs.Depth.Agenda
import Proofs.Depth.Expansion
import Proofs.StartFile

/-! Totality and the exact preflight verdict for an arbitrary represented program. Outstanding paths, including zero-cost ones, give a strict measure. -/

namespace RustM3.Depth

open Aeneas.Std katlang_kernel RustM2 parser parser.measure Grammar Storage

section

open diagnostics

variable {m : Parser} {ds : List Diagnostic} {cap : Nat}

def taller (a b : Usize) := if b > a then b else a

theorem taller_val (a b : Usize) : (taller a b).val = max a.val b.val := by
  simp only [taller,UScalar.lt_equiv]
  split <;> omega

theorem visit {w : Work} {xs js} (agenda : Agenda m.tree js xs) (slots : Slots w.tasks w.pending js)
    (live : m.input.stopped = false) (facts : Anchors m) (ok : Retains m.input.notes ds cap)
    (bound : ds.length + w.missing.val.length + xs.length ≤ Usize.max) :
    OutcomeOf m ds cap (measure.Parser.preflight_loop0 w m) (check w.height.val w.missing.val xs) := by
  cases agenda with
  | none => exact done slots live ok bound
  | @next r a sp js tail rep low next =>
    cases sp with
    | join k loc miss kids =>
      obtain ⟨inc,children⟩ := step rep facts low
      obtain ⟨p,move,depth,site⟩ := inc
      obtain ⟨v,pop,kept,hv,mv⟩ := pull slots
      simp only [route,←site,←depth,List.cons_append] at bound ⊢
      simp only [List.length_cons,List.length_append] at bound
      rw [measure.Parser.preflight_loop0,pop]
      simp [move]
      by_cases over : 640 < p.depth.val
      · rw [check_large over]
        obtain ⟨n,get,ret⟩ := RustM3.record _ _ _ (tooDeep p.nearest) ok (by omega)
        simp only [tooDeep] at get
        refine ⟨n,?_,ret⟩
        simp [over,get,noted]
      have safe := Nat.le_of_not_gt over
      rw [check_small safe]
      let u := {v with height := taller v.height p.depth}
      have bodies := length p kids
      have others := next.room
      have space : v.missing.val.length < Usize.max := by rw [mv]; omega
      obtain ⟨q,ps,get,ready,repr,high,extra⟩ :=
        children p u js kept (by omega) space
      have le : miss.toList.length ≤ 1 := by cases miss <;> simp
      simp only [u,mv,hv] at high extra
      have queue := next.add repr safe
      have rest : ds.length + q.missing.val.length +
          (routes p.depth.val p.nearest kids ++ tail).length ≤ Usize.max := by
        simp only [extra,List.length_append];omega
      have run := visit queue ready live facts ok rest
      rw [high,taller_val,extra] at run
      have choose : (if v.height.val < p.depth.val then Result.ok p.depth else Result.ok v.height) =
          .ok (taller v.height p.depth) := by simp only [taller,UScalar.lt_equiv];split <;> rfl
      simp only [ite_eq_right over,choose,bind_ok]
      dsimp only [u] at get
      rw [get,bind_ok]
      exact run
termination_by xs.length
decreasing_by
  subst xs
  subst sp
  simp [route,←site,←depth]

theorem preflight {b root} (r : Reads m.tree (.body b) (.scope root)) (map : Anchors m)
    (live : m.input.stopped = false) (kept : Retains m.input.notes ds cap)
    (bound : ds.length + (weightedPaths root).length ≤ Usize.max) :
    OutcomeOf m ds cap (measure.Parser.preflight m b) (check 0 [] (weightedPaths root)) := by
  let w : Work := ⟨alloc.vec.Vec.new _,0#usize,0#usize,alloc.vec.Vec.new _⟩
  let p : Path := ⟨0#usize,none⟩
  have huge := RustM2.room
  have empty : Slots w.tasks w.pending [] := Slots.empty
  obtain ⟨v,ps,push,ready,rep,high,miss⟩ := pushed (.body r) p w [] empty (by simp;omega)
  have queue : Agenda m.tree (ps.map (p,·) ++ []) (weightedPaths root) := by
    have q := Agenda.add Agenda.none rep (p := p) (by simp [p])
    simpa [p,routes,weightedPaths] using q
  have run := visit queue ready live map kept (by simpa [miss,w] using bound)
  rw [high,miss] at run
  simp [measure.Parser.preflight,w,p] at push ⊢
  rw [push,bind_ok]
  exact run

end

/-! Attach the structural verdict to a completed grammar derivation, retaining prior messages. -/

section

open diagnostics

variable {text : Text} {cap : Usize} {ds extra : List Diagnostic} {m q : Parser} {s : Source}
  {p : Point} {root : Syntax.Scope}

def make (m : Parser) (n : Notices) (k : Option Usize) : raw.Document :=
  ⟨m.input.tape.tokens,m.numbers,m.tree,k.map (fun _ => 0#usize),n,m.input.first_reserved,k⟩

theorem delayed (t : raw.Tree) (es : List Entry) :
    List.Forall₂ (ReportOf t) ((es.filterMap Entry.missing).map missingAt)
      (es.filterMap (fun v => v.missing.map (fun loc => report .MissingOutput loc))) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    cases h : e.missing with
    | none => simpa [h] using ih
    | some s =>
      simp only [List.filterMap_cons,h,Option.map_some,List.map_cons]
      exact .cons (.recorded (.plain (by trivial))) ih

theorem finalGroup
    (start : Parser.drive m text = .ok q)
    (live : q.input.stopped = false)
    (endOfFile : reader.Reader.is q.input .EndOfFile = .ok true)
    (flight : OutcomeOf q (ds ++ extra) (min cap.val 1000)
      (measure.Parser.preflight q 0#usize) (check 0 [] (weightedPaths root)))
    (view : Reads q.tree (.body 0#usize) (.scope root))
    (logs : List.Forall₂ (ReportOf q.tree) extra p.notes)
    (first : p.reserved = q.input.first_reserved)
    (tokens : q.input.tape = m.input.tape) (numbers : q.numbers = m.numbers)
    (syntaxEnd : whole s (finalTree p root)) :
    ∃ d, Parser.complete m text 0#usize = .ok d ∧ Final s m ds cap (finalTree p root) d := by
  unfold check at flight
  unfold finalTree
  dsimp only
  cases eq : (weightedPaths root).find? (fun v => decide (640 < v.height)) with
  | some e =>
    rw [eq] at flight
    obtain ⟨n,get,kept⟩ := flight
    refine ⟨make q n none,?_,?_,congrArg layout.Tape.tokens tokens,numbers,
      trivial,first,rfl,extra ++ [tooDeep e.blame],concatenate logs
        (.cons (.recorded (.plain (by trivial))) .nil),?_⟩
    · simp [Parser.complete,start,live,endOfFile,get,core.option.Option.is_some,noted,make]
    · simpa [finalTree,eq] using syntaxEnd
    simpa [make] using kept
  | none =>
    rw [eq] at flight
    obtain ⟨i,n,get,height,kept⟩ := flight
    refine ⟨make q n (some i),?_,?_,congrArg layout.Tape.tokens tokens,numbers,view,first,
      congrArg some height.symm,extra ++ _,concatenate logs (delayed _ _),?_⟩
    · simp [Parser.complete,start,live,endOfFile,get,core.option.Option.is_some,noted,make]
    · simpa [finalTree,eq] using syntaxEnd
    simpa [make] using kept

end

/-! Connect successful completion or a terminal syntax failure to the document returned by the real production driver. -/

section

open diagnostics Machine

variable {text : Text} {cap : Usize} {ds extra : List Diagnostic} {m q : Parser} {s : Source}
  {p : Point} {root : Syntax.Scope}

structure EndState (s : Source) (m q : Parser) (p : Point) (ds extra : List Diagnostic)
    (cap : Usize) : Prop where
  tokens : q.input.tape = m.input.tape
  numbers : q.numbers = m.numbers
  first : p.reserved = q.input.first_reserved
  messages : List.Forall₂ (ReportOf q.tree) extra p.notes
  prefixHeld : Retains q.input.notes (ds ++ extra) (min cap.val 1000)
  page : Realizes s q.input.tape
  cursor : q.input.at.val = p.index

def Derived (s : Source) :=
  Derives (syntaxRules s) (syntaxRules s (.scope .file {})) {}

def FileResult (s : Source) (m : Parser) (ds : List Diagnostic) (cap : Usize) (text : Text) : Prop :=
  ∃ out d, Parser.complete m text 0#usize = .ok d ∧ Final s m ds cap out d

theorem halted {xs} (proof : Derived s (.halted p)) (bad : p.notes.any isError = true)
    (h : EndState s m q p ds extra cap) (stopped' : q.input.stopped = true)
    (initial : Pending m.stack [Machine.start]) (run : Steps text m [Machine.start] q xs) :
    FileResult s m ds cap text := by
  obtain ⟨st,_,drive⟩ := run.stopped initial stopped'
  refine ⟨stopped p,make q q.input.notes none,?_,⟨_,proof,rfl,bad⟩,
    congrArg layout.Tape.tokens h.tokens,h.numbers,trivial,h.first,rfl,extra,h.messages,h.prefixHeld⟩
  simp [Parser.complete,drive,stopped',core.option.Option.is_some,make]

theorem completed (proof : Derived s (.endOf p root))
    (end' : p.index = s.page.words.length) (closed : p.expected = []) (level : p.nesting = 0)
    (h : EndState s m q p ds extra cap) (active : q.input.stopped = false)
    (initial : Pending m.stack [Machine.start]) (run : Steps text m [Machine.start] q [])
    (view : Reads q.tree (.body 0#usize) (.scope root)) (map : Anchors q)
    (bound : (ds ++ extra).length + (weightedPaths root).length ≤ Usize.max) :
    FileResult s m ds cap text := by
  obtain ⟨st,_,drive⟩ := run.finished initial
  let v := {q with stack := st}
  have active' : v.input.stopped = false := active
  have inherited : Anchors v := fun i g a b cs e => map i g a b cs e
  have flight := preflight (m := v) view inherited active' h.prefixHeld bound
  have eof := Recovery.check (r := q.input) h.page.toAligned .EndOfFile
  rw [h.cursor,end',(s.page.final _).mpr (Nat.le_refl _)] at eof
  refine ⟨finalTree p root,finalGroup drive active' ?_ flight view h.messages h.first h.tokens
    h.numbers ⟨_,proof,end',closed,level,rfl⟩⟩
  simpa using eof

end

end RustM3.Depth
