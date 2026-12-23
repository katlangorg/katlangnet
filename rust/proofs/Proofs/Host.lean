import Relations.Host
import Proofs.WholeSource
import Proofs.Provenance.Reports

/-! The terminal verdict reads the uncapped history. No caller
hypothesis about the events retained by the diagnostic bag is needed. -/

namespace RustM3.Host

open Aeneas.Std katlang_kernel Grammar Storage diagnostics

variable {doc : raw.Document} {ds es : List Diagnostic} {ms : List Message}
  {t : raw.Tree} {cap : Nat} {profile : reader.Profile} {text : Units}

theorem types {d m} (r : ReportOf t d m) : limits [d] = noted m := by
  cases r with
  | @recorded p _ _ _ a =>
    cases a
    case plain => cases p <;> rfl
    all_goals rfl

theorem suffix (h : List.Forall₂ (ReportOf t) es ms) :
    limits es = policy [] ms := by
  induction h with
  | nil => rfl
  | @cons d m _ _ related _ ih =>
    have step := types related
    have x : (limits [d]).source = false := by
      rw [step]
      unfold noted flags
      split <;> rfl
    have bn := congrArg Limits.nesting step
    have bc := congrArg Limits.chain step
    have bs := congrArg Limits.structure step
    have pl := congrArg Limits.source ih
    have pn := congrArg Limits.nesting ih
    have pc := congrArg Limits.chain ih
    have ps := congrArg Limits.structure ih
    simp [policy,limits] at x bn bc bs pl pn pc ps ⊢
    simp [x,bn,bc,bs,pn,pc,ps]
    exact pl

theorem history (h : History doc ds ms cap) :
    doc.diagnostics.limits = policy ds ms := by
  obtain ⟨a,logs,kept⟩ := h
  have rest := suffix logs
  have pl := congrArg Limits.source rest
  have pn := congrArg Limits.nesting rest
  have pc := congrArg Limits.chain rest
  have ps := congrArg Limits.structure rest
  rw [kept.recorded]
  simp [policy,limits] at pl pn pc ps ⊢
  simp [pn,pc,ps]
  intro x mem impossible
  rw [pl x mem] at impossible
  contradiction

open Provenance

theorem neutral {xs i l c n ts vs} (h : Lex.Spells xs i l c n ts vs ds) :
    limits ds = noneSet := by
  induction h with
  | eof => rfl
  | lf _ _ ih | space _ _ _ ih => exact ih
  | token _ _ _ _ _ _ _ ih =>
    unfold Lex.issues
    split
    · exact ih
    simpa [limits] using ih

theorem noFlags (h : ∀ m ∈ ms, noted m = noneSet)
    (test : Limits → Bool) (empty : test noneSet = false) :
    ms.any (fun m => test (noted m)) = false := by
  by_contra notEmpty
  obtain ⟨m,mem,hit⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false notEmpty)
  rw [h _ mem,empty] at hit
  contradiction

theorem tailLimit {s : Source} (h : All (Ordinary s) ms) (m : Message) :
    policy [] (ms ++ [m]) = noted m := by
  have clear := @noFlags ms (fun x mem => (h x mem).2)
  have noSource : (noted m).source = false := by
    unfold noted flags
    split <;> rfl
  simp [policy,limits,List.any_append,clear Limits.nesting rfl,
    clear Limits.chain rfl,clear Limits.structure rfl]
  cases found : noted m
  rw [found] at noSource
  simpa using noSource

theorem finalLimit {s : Source} {p : Point} (h : LogAt s p) (root : Syntax.Scope) :
    count (policy [] (finalTree p root).reports) = (finalTree p root).root.isNone.toNat := by
  unfold finalTree
  dsimp only
  split
  · rw [tailLimit h.1]
    rfl
  generalize weightedPaths root = paths
  have clean : ∀ m ∈ p.notes ++ paths.filterMap (fun x =>
      x.missing.map (fun loc => report .MissingOutput loc)), noted m = noneSet := by
    intro m mem
    rcases List.mem_append.mp mem with early|late
    · exact (h.1 m early).2
    obtain ⟨item,_,eq⟩ := List.mem_filterMap.mp late
    cases t : item.missing with
    | none => simp [t] at eq
    | some loc => simp [t] at eq;subst m;rfl
  have clear := noFlags clean
  simp [policy,limits,count,clear Limits.nesting rfl,clear Limits.chain rfl,clear Limits.structure rfl]

theorem terminal {ts ns out} (lex : Lex.Document text ts ns ds) (g : language text ts ns profile out) :
    count (policy ds out.reports) = out.root.isNone.toNat := by
  unfold language at g
  unfold Lex.Document at lex
  split at g <;> rename_i bound
  · rw [ite_eq_left bound] at lex
    have unchanged : policy ds out.reports = policy [] out.reports := by
      unfold policy
      rw [neutral lex]
      rfl
    rw [unchanged]
    obtain ⟨s,link,result,derived,finished⟩ := g
    have h := Provenance.page link
    have sources := Traced.holds h.closed derived
      (h.scope .file (ItemsAt.empty _)) (initialLog s)
    cases result with
    | halted q =>
      obtain ⟨rfl,_⟩ := finished
      obtain ⟨before,last,final,normal,one⟩ := sources.2
      change count (policy [] q.notes) = 1
      rwa [final,tailLimit normal]
    | endOf p root =>
      obtain ⟨_,_,_,rfl⟩ := finished
      exact finalLimit sources.1 root
  · rw [ite_eq_right bound] at lex
    rw [lex.2.2,g.2.2]
    rfl

theorem reports : HostReports := by
  intro text profile
  obtain ⟨_,_,ds,out,part,syntaxRule,_⟩ := source_parser text lexer.MAX_NOTICES profile
  refine ⟨_,_,ds,out,part,syntaxRule,?_⟩
  intro capacity
  obtain ⟨d,run,ts,ns,storage,reserved,height,sink⟩ :=
    source_complete _ _ _ _ _ _ part syntaxRule capacity
  refine ⟨d,run,⟨ds,out,?_,?_,storage,reserved,height,sink⟩,history sink,?_,?_⟩
  · rw [ts,ns]
    exact part
  · rw [ts,ns]
    exact syntaxRule
  · rw [history sink,terminal part syntaxRule]
    have eq := Storage.present storage
    cases left : out.root <;> cases right : d.root <;> simp [left,right] at eq ⊢
  have error : decide (0 < d.diagnostics.errors.val) = (ds.any errorBit || out.reports.any isError) := by
    have same := sink.clear_iff
    cases b : (ds.any errorBit || out.reports.any isError)
    · have := same.mpr b; simp [this]
    · have bad : d.diagnostics.errors.val ≠ 0 := by intro good; have no := same.mp good; simp [b] at no
      exact decide_eq_true (Nat.pos_of_ne_zero bad)
  intro v
  rw [verdict,history sink,error]
  constructor
  · rintro ⟨_,_,_,_,p,r,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := onePartition part p
    rw [sameOut syntaxRule r]
  · exact fun h => ⟨_,_,_,_,part,syntaxRule,h⟩

end RustM3.Host
