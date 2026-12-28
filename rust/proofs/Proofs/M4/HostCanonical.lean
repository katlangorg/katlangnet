import Proofs.M4.HostExists
import Proofs.M4.HostWords
import Proofs.M4.TreeDeclared
import Proofs.M4.HostPassage

/-! The verdict of a submission is the outcome of the canonical admission
of the program that it stands for. Every submission of the public builder
that the canonical model can state has exactly one such program. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open CoreTree (Item occurs)
open Structural ParentGraph Admit.Walk

variable {g : graph.Graph} {acc : List host.Access} {l : Admit.Labels} {d : Network}

theorem submitted_names (names : Words.Identifies g.names) (table : Table g d) {e : host.Entry}
    (here : Admit.start e ∈ d.nodes) {stage : Admit.Stage} (prog : Program g acc l.word e stage)
    {xs : List preflight.Part} (t : Tour d [] [Admit.start e] xs) :
    (xs.findSome? (sameLevel g)).bind (named l g) =
      KatLang.duplicateNameViolation? (Admit.submitted stage) := by
  cases prog with
  | expression view => exact repeats_follow names table here (.expr view) t
  | algorithm view =>
    rw [repeats_follow names table here (.body view) t,KatLang.duplicateNameViolation?,
      Admit.submitted,KatLang.declarationOccurrencesExpr]
    rfl

theorem run_admitted {e : KatLang.Expr} (one : KatLang.checkIncomingProgram e = .ok ())
    (two : (KatLang.identifyPropertyExpr e).run' 0 = e) (three : KatLang.checkProgramAdmission e = .ok ())
    {α : Type} (run : KatLang.Expr → KatLang.EvalM α) : KatLang.withAdmittedProgram e run = run e := by
  rw [KatLang.withAdmittedProgram,two]
  simp only [KatLang.validateIncomingProgram,one,KatLang.validateExplicitParamOutputInvariantExpr,three]
  rfl

theorem run_refused {e : KatLang.Expr} {w : KatLang.AdmissionViolation}
    (one : KatLang.checkIncomingProgram e = .ok ())
    (two : (KatLang.identifyPropertyExpr e).run' 0 = e)
    (three : KatLang.checkProgramAdmission e = .error w)
    {α : Type} (run : KatLang.Expr → KatLang.EvalM α) (state : KatLang.EvalState) :
    (KatLang.withAdmittedProgram e run).runState state = (.error w.toError,state) := by
  rw [KatLang.withAdmittedProgram,two]
  simp only [KatLang.validateIncomingProgram,one,KatLang.validateExplicitParamOutputInvariantExpr,three]
  rfl

theorem runs_follow {v : admission.Verdict} {e : KatLang.Expr}
    (one : KatLang.checkIncomingProgram e = .ok ())
    (two : (KatLang.identifyPropertyExpr e).run' 0 = e)
    (three : Admit.Follows l g v (Admit.tested (.program e))) : Runs l g v e := by
  intro α run
  constructor
  · rintro rfl
    generalize same : Admit.tested (.program e) = x at three
    cases x with
    | ok u => exact run_admitted one two same run
    | error => cases three
  · rintro f rfl
    generalize same : Admit.tested (.program e) = x at three
    cases x with
    | ok u => cases three
    | error w => exact ⟨w,three,run_refused one two same run⟩

theorem judge {v : admission.Verdict} {stage : Admit.Stage}
    (one : KatLang.checkIncomingProgram (Admit.submitted stage) = .ok ())
    (two : (KatLang.identifyPropertyExpr (Admit.submitted stage)).run' 0 = Admit.submitted stage)
    (three : Admit.Follows l g v (Admit.tested stage)) : Judged l g v stage := by
  refine ⟨one,two,three,?_⟩
  rintro x rfl
  exact runs_follow one two three

theorem submitted_conflict {acc : Slice host.Access} (names : Words.Identifies g.names)
    (table : Table g d) {e : host.Entry} (here : Admit.start e ∈ d.nodes) {stage : Admit.Stage}
    (image : Image g acc.val l e stage) {first : Option admission.Conflict}
    (run : Written.Keys.FirstConflict g acc d (Admit.start e) first) :
    (first = none → KatLang.declarationViolation? (Admit.submitted stage) = none) ∧
      ∀ c, first = some c → Plain g → Printed → ∃ w,
        KatLang.declarationViolation? (Admit.submitted stage) = some w ∧
          Admit.means l g (.Declaration c) = some w := by
  have prog := image.program
  cases prog with
  | expression view => exact declared_follows table here (.expr view) names image.labels run rfl
  | algorithm view =>
    refine declared_follows table here (.body view) names image.labels run ?_
    rw [Admit.submitted,KatLang.declarationOccurrencesExpr]
    rfl

end RustM4.HostTree

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural HostTree

variable {s : host.Submission} {e : host.Entry} {l : Admit.Labels} {stage : Admit.Stage}

/-- Once the declarations agree, the names and the rules decide alike. -/
theorem concluded {g : graph.Graph} {a : alloc.vec.Vec host.Access} {v : admission.Verdict}
    {b : ParentGraph.Network} {xs : List preflight.Part} (names : Words.Identifies g.names)
    (table : Admit.Walk.Table g b) (here : Admit.start e ∈ b.nodes)
    (tour : ParentGraph.Tour b [] [Admit.start e] xs)
    (space : g.names.words.val.length < Usize.max) (image : Image g a.val l e stage)
    (valid : ValidatedSubmission s e g a b xs) (run : host.submit s e = .ok ⟨g,a,e,v⟩)
    (declared : KatLang.declarationViolation? (Admit.submitted stage) = none) :
    HostRules.Stopped g e v ∨ Judged l g v stage := by
  obtain ⟨clear,double⟩ := valid
  obtain ⟨incoming,identified,tokens⟩ := submitted_tokens table here image.program
  have order := submitted_names names table here image.program tour
  cases hit : xs.findSome? (Admit.Walk.sameLevel g) with
  | none =>
    obtain ⟨w,_,valid,_,stop⟩ := clear hit space
    cases Result.ok_injective (run.symm.trans stop)
    refine valid.imp_right fun lang => judge incoming identified ?_
    rw [Admit.priority]
    simp only [Admit.judged,tokens,declared,←order,hit]
    exact validated_follows names image.labels table here image.program lang.1
  | some m =>
    obtain ⟨p,get,stop⟩ := double m hit
    cases Result.ok_injective (run.symm.trans stop)
    refine .inr (judge incoming identified ?_)
    rw [Admit.priority]
    simp [Admit.judged,tokens,declared,←order,hit,named,Admit.means,Admit.Follows,get]

theorem packed_rows {g t : graph.Graph} {a b : Registration.Accesses} {ps : Registration.Parents}
    (h : Registration.Packed g a ps t b) : t.rows = g.rows := by
  induction h with
  | nil => rfl
  | more add _ ih => rw [ih,add.frame]

/-- What the canonical program is built from. -/
theorem soil {levels : List host.Level} (built : Built s levels) {g : graph.Graph}
    {a : Registration.Accesses} (packedAt : Registration.Packed s.arena s.access s.parents.val g a)
    (maps : Maps s g) (good : WellFormed s e g a) {word : graph.Name → String}
    (letters : Lettered g word) : Soil g a.val word s.arena.bodies.val.length := by
  obtain ⟨flag,_,terms,_,_,patterns,bodies,members,policies⟩ := good
  have sound := Shape.sound built packedAt
  rw [flag] at sound
  refine ⟨sound,?_,maps.2,letters,fun v mem => (terms v mem).1,patterns,
    fun p mem => (members p mem).1,?_,fun b mem => (bodies b mem).2.2.1⟩
  · rw [packed_rows packedAt]
    exact congrArg Prod.snd built.ready.1
  · rwa [RustM2.deref_val] at policies

/-- The answer to a well-formed submission within the depth limit. -/
theorem answered {levels : List host.Level} (built : Built s levels) {g : graph.Graph}
    {a : Registration.Accesses}
    (packedAt : Registration.Packed s.arena s.access s.parents.val g a) (maps : Maps s g)
    (good : WellFormed s e g a) {b : ParentGraph.Network} {st : admission.order.Order}
    (table : Admit.Walk.Table g b) (here : Admit.start e ∈ b.nodes)
    (seq : Admit.Walk.Sequence g b (Admit.start e) st) (distinct : DistinctSubmission s e g a b)
    (compared : Written.Keys.Room g (alloc.vec.Vec.deref a) → ComparedSubmission s e g a b) :
    HostAnswer s e g a := by
  obtain ⟨xs,tour,_,_⟩ := seq.visit
  have names : Words.Identifies g.names := by
    rw [Vocabulary.packed packedAt]
    exact (Vocabulary.built built).identifies
  refine ⟨fun room => ⟨b,st,table,here,seq,compared room⟩,?_,
    fun l l' x y one two => program_one one.program two.program,?_⟩
  · intro able
    have state := able b table here
    obtain ⟨word,letters⟩ := letters_exist state.names
    exact image_grows (soil built packedAt maps good letters) table here state seq.post tour
      (seq.same xs tour)
  intro enough space
  have roomy : g.names.words.val.length < Usize.max := by rw [Vocabulary.packed packedAt]; exact enough
  have bill {v} (run : host.submit s e = .ok ⟨g,a,e,v⟩) (data : HostRules.DataRoot g (Admit.start e)) :
      HostRules.PlainResult g (Admit.start e) v := by
    have simple (p) (mem : p ∈ xs) := data _ table here p ((tour.exact p).mp mem)
    have stamps : xs.filterMap (Admit.Walk.written g) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro p mem
      have kind := simple p mem
      cases p <;> simp [Admit.Walk.written,HostRules.simple] at kind ⊢
    have apart : (Admit.Walk.stamps g xs).Nodup := by simp [Admit.Walk.stamps,stamps]
    have clear : xs.findSome? (Admit.Walk.sameLevel g) = none := by
      rw [List.findSome?_eq_none_iff]
      intro p mem
      have kind := simple p mem
      cases p <;> simp [HostRules.simple,Admit.Walk.sameLevel,Admit.Walk.group,
        Admit.Walk.stored,Duplicate.candidate,Duplicate.second] at kind ⊢
    obtain ⟨w,_,_,shown,sent⟩ := (distinct xs tour apart).1 clear roomy
    have same : v = w := by
      have eq := Result.ok_injective (run.symm.trans sent)
      cases eq
      rfl
    exact same.symm ▸ shown data
  have settled (valid : ValidatedSubmission s e g a b xs)
      (quiet : ∀ l stage, Image g a.val l e stage →
        KatLang.declarationViolation? (Admit.submitted stage) = none) :
      ∃ v, host.submit s e = .ok ⟨g,a,e,v⟩ ∧ HostRules.AfterStructure g v ∧
        ∀ l stage, Image g a.val l e stage →
        HostRules.Stopped g e v ∨ Judged l g v stage := by
    have pick : ∃ v, host.submit s e = .ok ⟨g,a,e,v⟩ ∧ HostRules.AfterStructure g v := by
      cases hit : xs.findSome? (Admit.Walk.sameLevel g) with
      | none =>
        obtain ⟨v,limits,_,_,run⟩ := valid.1 hit roomy
        exact ⟨v,run,.checked limits⟩
      | some m =>
        obtain ⟨_,_,run⟩ := valid.2 m hit
        exact ⟨_,run,.duplicate⟩
    obtain ⟨v,run,limits⟩ := pick
    exact ⟨v,run,limits,fun l stage image =>
      concluded names table here tour roomy image valid run (quiet l stage image)⟩
  by_cases apart : (Admit.Walk.stamps g xs).Nodup
  · obtain ⟨v,run,limits,all⟩ := settled (distinct xs tour apart) fun _ _ image =>
      submitted_declared table here image.program tour apart
    exact ⟨v,run,limits,bill run,fun l stage image _ => all l stage image⟩
  have shared : ¬Distinct g e := fun h => apart (h b xs table here tour)
  obtain ⟨c,choice,answer⟩ := compared (space.resolve_left shared)
  have reads {l stage} (image : Image g a.val l e stage) :=
    submitted_conflict (acc := alloc.vec.Vec.deref a) names table here
      (by rw [RustM2.deref_val]; exact image) choice
  cases c with
  | none =>
    obtain ⟨v,run,limits,all⟩ := settled (answer xs tour) fun _ _ image => (reads image).1 rfl
    exact ⟨v,run,limits,bill run,fun l stage image _ => all l stage image⟩
  | some diff =>
    obtain ⟨loc,_,run⟩ := answer
    refine ⟨_,run,.conflict,bill run,fun l stage image known => ?_⟩
    obtain ⟨plain,printed⟩ := (known _ diff rfl rfl).resolve_left shared
    obtain ⟨w,hit,mean⟩ := (reads image).2 diff rfl plain printed
    obtain ⟨incoming,identified,tokens⟩ := submitted_tokens table here image.program
    refine .inr (judge incoming identified ?_)
    rw [Admit.priority]
    simp [Admit.judged,tokens,hit,Admit.Follows,mean]

theorem verdict {levels : List host.Level} (e : host.Entry) (built : Built s levels)
    (small : Compact s) : ∃ g a, Registration.Packed s.arena s.access s.parents.val g a ∧
      ((¬WellFormed s e g a ∧ host.submit s e = .ok ⟨g,a,e,.Malformed⟩) ∨
       (WellFormed s e g a ∧ ∃ d : Diagram, Layout g .Evaluation d ∧ Admit.start e ∈ d.nodes ∧
        ((¬Below d (Admit.start e) 300 ∧ ∃ err, host.submit s e = .ok ⟨g,a,e,.Structure err⟩ ∧
          FirstRefusal g .Evaluation d 300#usize (Admit.start e) err) ∨
         (Below d (Admit.start e) 300 ∧ HostAnswer s e g a)))) := by
  obtain ⟨g,a,packedAt,maps,first⟩ :=
    passage built.valid.1 small.registration (stored built) small.layout e
  refine ⟨g,a,packedAt,first.imp id ?_⟩
  rintro ⟨good,d,_,layout,_,start,_,_,deep⟩
  refine ⟨good,d,layout,start,deep.imp id ?_⟩
  rintro ⟨ok,_,_,_,walk,_⟩
  obtain ⟨b,st,table,here,_,_,_,seq,rest⟩ := walk small.scan
  obtain ⟨distinct,compared⟩ := rest small.tokens (congrArg Prod.snd built.ready.1)
  exact ⟨ok,answered built packedAt maps good table here seq distinct compared⟩

end RustM4.Host.Storage
