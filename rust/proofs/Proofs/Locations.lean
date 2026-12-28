import Proofs.Theorems

/-! Span bounds and coordinates for the public adapter on every M2 input. -/

namespace RustM2

open KatLang katlang_kernel

namespace Locations

open Aeneas.Std

def Located (t : Text) (s : Span) := s.start.val < s.end.val ∧ s.end.val ≤ t.val.length

structure Valid (t : Text) (ts : List Tok) : Prop where
  each : ∀ tok ∈ ts, Located t tok.span
  order : ts.Pairwise (fun a b => a.span.start.val < b.span.start.val)

variable {t : Text} {ts us : List Tok} {x : Tok} {s : Span}

theorem token_ranges {i xs} (h : Spells i xs ts) (length : i + xs.length = t.val.length) :
    Valid t ts := by
  induction h with
  | nil => exact ⟨by simp,.nil⟩
  | space _ _ ih => exact ih (by simp only [List.length_cons] at length; omega)
  | symbol _ first last rest ih | word _ _ _ _ first last rest ih =>
    simp only [List.length_cons,List.length_append] at length last
    have tail := ih (by omega)
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,tail.order⟩⟩
    · intro tok mem
      rcases List.mem_cons.mp mem with rfl|tl
      · simp only [Located,first,last]; omega
      exact tail.each _ tl
    · intro tok mem
      have := rest.lower tok mem
      simp only [first]
      omega

theorem Valid.sub (v : Valid t ts) (h : us.Sublist ts) : Valid t us :=
  ⟨fun _ m => v.each _ (h.subset m),v.order.sublist h⟩

theorem Valid.left (v : Valid t (ts ++ us)) : Valid t ts := v.sub (List.sublist_append_left _ _)
theorem Valid.right (v : Valid t (ts ++ us)) : Valid t us := v.sub (List.sublist_append_right _ _)
theorem Valid.tail (v : Valid t (x::ts)) : Valid t ts := v.sub (List.sublist_cons_of_sublist _ (.refl _))

theorem Valid.gap (v : Valid t (ts ++ us)) {a b : Tok} (ma : a ∈ ts) (mb : b ∈ us) :
    Located t (extent a.span b.span) := by
  have cmp := (List.pairwise_append.mp v.order).2.2 _ ma _ mb
  have h := v.right.each b mb
  exact ⟨Nat.lt_trans cmp h.1,h.2⟩

theorem leaf {e arg} (h : Leaf arg ts e) (v : Valid t ts) : Located t e.span := by
  cases h with
  | boolean | parameter => exact v.each _ (.head _)
  | empty => exact Valid.gap (ts := [_]) (us := [_]) v (.head _) (.head _)
  | call => exact Valid.gap (ts := [_,_]) (us := [_]) v (.head _) (.head _)
  | group _ => exact v.gap (.head _) (.head _)

theorem argument_spans {args} (h : Sep Argument ts args) (v : Valid t ts) :
    ∀ a ∈ args, Located t a.expression.span := by
  have one {ws a} (a' : Argument ws a) (proof : Valid t ws) : Located t a.expression.span := by
    cases a' with
    | one term => exact leaf term proof
    | spread term _ => exact leaf term proof.left
  induction h with
  | one arg => simpa using one arg v
  | more arg _ ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl|tl
    · exact one arg v.left
    exact ih v.right.tail _ tl

theorem arguments {a issue z} (kind : Args z ts a issue) (v : Valid t ts) (r : Located t z) :
    (∀ arg ∈ a, Located t arg.expression.span) ∧ (∀ c, issue = some c → Located t c) := by
  cases kind with
  | nil => exact ⟨by simp,by simp⟩
  | some items => exact ⟨argument_spans items v,by simp⟩
  | trailing items =>
    refine ⟨argument_spans items v.left,?_⟩
    intro c e
    cases e
    exact r

theorem application {a issue} (h : Input t ⟨.Application a,issue⟩) :
    Located t a.name ∧ Located t a.site ∧
      (∀ arg ∈ a.arguments.val, Located t arg.expression.span) ∧
      (∀ c, issue = some c → Located t c) := by
  obtain ⟨ts,lex,rows⟩ := h.grammar
  have v := token_ranges (t := t) lex (Nat.zero_add _)
  cases rows with
  | @call before after between n l r eq lf c o z ps bs args _ params body actual head expr kind =>
    have nameV := v.left.left.left.left.left.left.left.left.left.right
    have right := v.left.right
    have siteV : Located t (extent c z) :=
      v.left.gap (a := ⟨.Name,c⟩) (b := ⟨.Close,z⟩)
        (List.mem_append_left _ (List.mem_append_right _ (.head _))) (.head _)
    exact ⟨nameV.each _ (.head _),siteV,arguments kind v.left.left.right (right.each _ (.head _))⟩

def Point (t : Text) (i : Usize) : Prop :=
  ∃ p, source.position t i = .ok (.Ok p) ∧
    (p.line.val,p.column.val) = (t.val.take i.val).foldl advance (1,1)

def Positions (t : Text) (s : Span) : Prop := Located t s ∧ Point t s.start ∧ Point t s.end

theorem Located.positions (h : Located t s) (small : t.val.length ≤ 4096) : Positions t s :=
  ⟨h,coordinates _ _ small ((Nat.le_of_lt h.1).trans h.2),coordinates _ _ small h.2⟩

def diagnosticLocated (t : Text) : elaboration.Diagnostic → Prop
  | .UnexpectedToken s | .InvalidCollectingBinding s => Positions t s
  | .Source _ => False

/-- All the metadata needed to read the report, including ASCII name
slices for error messages and for passive cache observation. -/
def Safe (t : Text) (r : evaluation.Report) : Prop :=
  (∀ head, r.procedure = some head → NameAt t head.name ∧ Elab.WellNamed t head.parameters.val) ∧
  (r.state.publication.isSome → r.procedure.isSome) ∧
  match r.answer with
  | .ArityMismatch e => r.procedure.isSome ∧ Positions t e.site
  | .Malformed d => diagnosticLocated t d
  | .Value _ _ => True

theorem bad_mem {zero xs arg} (h : firstBad zero xs = some arg) : arg ∈ xs := by
  unfold firstBad at h
  split at h
  · contradiction
  exact List.mem_of_find?_eq_some h

open Application

theorem requested {a : syntax.Application} (valid : RustBinder.Valid (ps t a))
    (gate : accepts t a = true) {bad : syntax.Argument} (m : bad ∈ wants t a) :
    bad ∈ a.arguments.val := by
  have conserve := (need_level_sources_conserve_the_supply (ps t a) (slots a) valid gate).1
  unfold wants requests at m
  cases hh : a.body.term <;> simp only [hh] at m <;> simp only [List.mem_filter,List.mem_flatMap,Option.mem_toList,
    List.not_mem_nil] at m
  next =>
    obtain ⟨⟨src,eq,mem⟩,_⟩ := m
    have inSlots : bad ∈ slots a := by
      rw [← conserve]
      exact List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? eq,mem⟩
    exact (List.mem_filter.mp inSlots).1

variable {a : syntax.Application} {issue : Option Span} {r : evaluation.Report}

theorem in_call (input : Input t ⟨.Application a,issue⟩)
    (clean : issueFor ⟨.Application a,issue⟩ = none)
    (live : Live t (.Application a) r) : Safe t r := by
  obtain ⟨_,lex,rows⟩ := input.grammar
  have named := Elab.facts input.length lex rows
  obtain ⟨_,site,args,_⟩ := application input
  have valid : RustBinder.Valid (ps t a) := by
    apply (Elab.valid _ _).mpr
    simp [issueFor] at clean
    split at clean
    · contradiction
    omega
  obtain ⟨head,st,_,_,_,trace,outcome⟩ := live
  change MatchesHead t (.Application a) r at head
  obtain ⟨p,hp⟩ : ∃ p, r.procedure = some p := by
    cases hp : r.procedure with
    | none => simp [MatchesHead,hp] at head
    | some p => exact ⟨p,rfl⟩
  simp [MatchesHead,hp] at head
  refine ⟨?_,by simp [hp],?_⟩
  · intro p' got
    rw [hp] at got
    cases got
    rw [head.1,head.2.1]
    exact ⟨named.decl,named.parameters⟩
  cases result : r.answer with
  | Value => trivial
  | Malformed => rw [result] at outcome; exact False.elim outcome
  | ArityMismatch e =>
    refine ⟨by simp [hp],Located.positions ?_ input.length⟩
    have blame (x : syntax.Argument) (mem : x ∈ a.arguments.val)
        (bad : nestedAt r x) : Located t e.site := by
      obtain ⟨err,eq,_,atSite,_⟩ := bad
      rw [result] at eq
      cases eq
      rw [atSite]
      exact args _ mem
    change Trace t (.Application a) r st at trace
    simp only [Trace] at trace
    split at trace
    next bad failed =>
      exact blame bad (List.mem_filter.mp (bad_mem failed)).1 trace.2
    next =>
      split at trace
      next gate =>
        have later := trace.2
        split at later
        next bad failed => exact blame bad (requested valid gate (bad_mem failed)) later
        next => simp [result] at later
      next =>
        obtain ⟨err,eq,_,atSite,_⟩ := trace.2
        rw [result] at eq
        cases eq
        rwa [atSite]

theorem on_refusal (input : Input t ⟨.Application a,issue⟩) {d}
    (bad : issueFor ⟨.Application a,issue⟩ = some d) (stop : Refusal d r) : Safe t r := by
  obtain ⟨answer,head,empty,_⟩ := stop
  simp only [Safe,answer,head,empty]
  refine ⟨by simp,by simp,?_⟩
  have ⟨n,_,_,closer⟩ := application input
  simp only [issueFor] at bad
  split at bad
  · cases bad
    exact n.positions input.length
  obtain ⟨s,eq,rfl⟩ := Option.map_eq_some_iff.mp bad
  exact (closer s eq).positions input.length

theorem on_literal {l} (input : Input t ⟨.Literal l,issue⟩)
    (reported : RustM2.Projected t (.Ok r)) : Safe t r := by
  have ok := integrated t _ input
  change ∃ program, (∀ res, evaluation.execute program = .ok res → Projected t res) ∧
    Elab.Prepared t (.Literal l) program at ok
  obtain ⟨program,eq,ready⟩ := ok
  cases program with
  | Literal x =>
    obtain ⟨y,done,_⟩ := Execution.literal_execution t x
    have same := (eq _ done).unique reported
    rw [same] at done
    simp [evaluation.execute,evaluation.State.empty,Execution.literal_value] at done
    subst r
    simp [Safe]
  | _ => exact False.elim ready

theorem reported {p : Parsed} (input : Input t p)
    (h : RustM2.Projected t (.Ok r)) : Safe t r := by
  obtain ⟨w,c⟩ := p
  cases w with
  | Literal => exact on_literal input h
  | Application a =>
    obtain ⟨r',eq,info⟩ := source_observation t _ input
    cases eq.unique h
    split at info
    next d bad => exact on_refusal input bad info
    next clean => exact in_call input clean info

end Locations
end RustM2
