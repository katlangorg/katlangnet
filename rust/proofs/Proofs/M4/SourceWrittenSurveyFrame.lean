import Proofs.M4.SourceWrittenSurveyClose
import Proofs.M4.SourceRecordingCarried

/-! Recover the frame of the actual rewrite. First read the visits on the
graph at the end of replay, to show that all the saved positions are in
range. This is the bound needed by the recording pass. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel RustM2 Ownership
open SourceFinalSurvey SourceRecording
open SourceScheduledRewriting (Inside Holds)

variable {g : graph.Graph} {b : Analysis}

def Here (g : graph.Graph) (n : graph.Node) := n.val < g.nodes.val.length

theorem fine (ok : Inside g) {x : graph.Term}
    (term : Host.Storage.TermAddress g g.bodies.val.length x) :
    Fine (Here g) g.nodes.val.length Shut g x := by
  refine ⟨fun _ _ => not_false,?_⟩
  have row (r : graph.Rows) (low : r.val < g.rows.val.length) :
      ∃ v, g.rows.val[r.val]? = some v ∧ ∀ n ∈ v.val, Good (Here g) g.nodes.val.length Shut g n :=
    ⟨_,List.getElem?_eq_getElem low,fun n hit => .old (ok.rows _ (List.getElem_mem low) n hit)⟩
  have args (v : alloc.vec.Vec graph.Node)
      (each : ∀ n ∈ v.val, Good (Here g) g.nodes.val.length Shut g n) :
      ∀ a ∈ arguments v.val, Good (Here g) g.nodes.val.length Shut g a.1 := by
    intro a hit
    apply each
    rw [←SourceChoosing.arguments_fst v.val]
    exact List.mem_map_of_mem hit
  cases term with
  | hole => exact ⟨[],rfl,nofun⟩
  | grace low =>
    refine ⟨_,rfl,?_⟩
    simp only [List.mem_singleton]
    rintro _ rfl
    exact .old low
  | ordinary fit =>
    cases x <;> simp only [Host.Bounds.Term] at fit
    all_goals try exact ⟨[],rfl,nofun⟩
    case Capture r | List r =>
      obtain ⟨v,list,each⟩ := row r fit
      simp only [children,list,Option.map_some,Option.some.injEq]
      refine ⟨_,rfl,?_⟩
      rintro a hit
      obtain ⟨n,mem,rfl⟩ := List.mem_map.mp hit
      exact each n mem
    case Call n r =>
      obtain ⟨v,list,each⟩ := row r fit.2
      simp only [children,list,Option.map_some,Option.some.injEq]
      refine ⟨_,rfl,?_⟩
      simp only [List.mem_cons]
      rintro a (rfl | hit)
      · exact .old fit.1
      exact args v each a hit
    case Select n r =>
      obtain ⟨v,list,each⟩ := row r fit.2
      simp only [children,list,Option.map_some,Option.some.injEq]
      refine ⟨_,rfl,?_⟩
      simp only [List.mem_cons]
      rintro a (rfl | hit)
      · exact .old fit.1
      obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
      exact each _ mem
    case Comparison n r =>
      have hit := List.getElem?_eq_getElem fit.2
      simp only [children,hit,Option.map_some,Option.some.injEq]
      refine ⟨_,rfl,?_⟩
      simp only [List.mem_cons]
      rintro a (rfl | atA)
      · exact .old fit.1
      obtain ⟨_,mem,rfl⟩ := List.mem_map.mp atA
      exact .old (ok.operands _ (List.getElem_mem fit.2) _ mem)
    case Dot n nm call rs fallback =>
      cases rs with
      | none =>
        refine ⟨_,rfl,?_⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro a (rfl | rfl)
        · exact .old fit.1
        exact .old fit.2.2.1
      | some r =>
        obtain ⟨v,list,each⟩ := row r (fit.2.2.2 r rfl)
        simp only [children,list,Option.map_some,Option.some.injEq]
        refine ⟨_,rfl,?_⟩
        simp only [List.mem_cons]
        rintro a (rfl | rfl | hit)
        · exact .old fit.1
        · exact .old fit.2.2.1
        exact args v each a hit
    case Binary =>
      refine ⟨_,rfl,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro a (rfl | rfl)
      · exact .old fit.1
      exact .old fit.2
    all_goals
      refine ⟨_,rfl,?_⟩
      simp only [List.mem_singleton]
      rintro _ rfl
      exact .old fit

theorem prior (x : Run b) :
    Receivers x.first x.picked ⟨b.scopes,b.facts,x.map⟩ := by
  have old := x.before
  rw [x.tables.1.program]
  exact ⟨old.length,old.origins,old.chained⟩

private theorem targets (x : Run b) :
    ∀ p ∈ x.map.places.val, p.rewritten.val < x.picked.nodes.val.length := by
  rw [x.tables.1.program]
  exact fun p hit => ((detected_of x.mapped x.clean).targets p hit).2

theorem planted (x : Run b) :
    ∃ W, SourceChoosing.Planted x.picked b.scopes x.map (SourceSettling.Placed b.scopes) W := by
  obtain ⟨W,start⟩ := (survey_step% selected_tables source_selection_rows) x.mapped x.clean
  exact ⟨W,SourceSelecting.planted_adds x.tables.1 start⟩

private theorem present (x : Run b) (unique : b.facts.recovered.entries.val = []) {n : graph.Node}
    (low : n.val < x.picked.nodes.val.length) :
    Roles.Present x.picked ⟨b.scopes,b.facts,x.map⟩ n :=
  (x.prefix (extended x.tables.1)).present (prior x) unique low

def output (g : graph.Graph) (i : graph.Instance) : List graph.Node :=
  ((g.bodies.val[i.val]?.bind fun a => g.rows.val[a.output.val]?).map (fun v => v.val)).getD []

private theorem saved (x : Run b) (f : Roles.Inputs) (unique : b.facts.recovered.entries.val = []) :
    Entered b.scopes x.picked b.selection.system := by
  obtain ⟨c,m,d,u,start,call,clean,same,_⟩ := closing_cached x
  let r : Roles.References := ⟨b.scopes,b.facts,x.map⟩
  have view : View x.picked r x.picked r := ⟨.refl _,present x unique,present x unique⟩
  obtain ⟨_,plants⟩ := planted x
  obtain ⟨_,done,_⟩ := traced view (.refl _) f plants (output x.picked) start call clean
  have z := done.entered
  refine ⟨by rw [same.order]; exact z.all,by rw [same.order]; exact z.once,?_,
    by rw [same.rows]; exact z.rows,?_,by rw [same.rows]; exact z.low,?_⟩
  · intro j key
    unfold SourceChoosing.Keyed at key
    rw [same.alike.signatures] at key
    exact z.sole j key
  · have eq := congrArg List.length same.alike.uses
    simp only [List.length_map] at eq
    exact eq.trans z.uses
  · rw [same.alike.signatures]; exact z.keys

theorem inside (x : Run b) : Inside x.picked := by
  have grow := extended x.tables.1
  have ok := detected_inside x.mapped x.clean
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a hit
    apply grow.body
    apply ok.bodies
    rw [x.tables.1.program] at hit
    exact hit
  · intro e hit
    apply grow.term
    apply ok.terms
    rw [x.tables.1.program] at hit
    exact hit
  · rw [x.tables.1.program]; exact ok.rows
  · rw [x.tables.1.program]; exact ok.operands
  · rw [x.tables.1.program]; exact ok.chains

theorem rewrite_start (x : Run b) :
    Sited (Here x.picked) x.picked.nodes.val.length Shut x.picked x.map ∧
    SourceRecording.Row (Here x.picked) x.picked.nodes.val.length Shut x.picked 0#usize := by
  have ok := inside x
  have base : Sited (Here x.picked) x.picked.nodes.val.length Shut x.picked x.map := by
    refine ⟨le_rfl,nofun,?_,?_⟩
    · intro n low
      exact ⟨low,_,List.getElem?_eq_getElem low,fine ok (ok.terms _ (List.getElem_mem low))⟩
    · intro n p read
      refine ⟨fun _ => .old (targets x p (List.mem_of_getElem? read)),fun late => ?_⟩
      have low := (List.getElem?_eq_some_iff.mp read).choose
      rw [(prior x).length] at low
      exact (Nat.not_lt_of_ge late low).elim
  obtain ⟨input,⟨_,entry⟩,_⟩ := x.mapped.toSettled
  obtain ⟨vec,stored,no⟩ := (loaded_empty input).1
  rw [← (SourceScheduledSettlement.opened entry).1] at stored
  have zero := ((detected_under x.mapped x.clean).trans (extended x.tables.1)).row stored
  exact ⟨base,not_false,vec,zero,by rw [no]; nofun⟩

theorem row_bounds (x : Run b) (f : Roles.Inputs) (unique : b.facts.recovered.entries.val = []) :
    ∀ v ∈ b.selection.system.rows.val, ∀ n ∈ v.val, n.val < x.picked.nodes.val.length := by
  intro row mem
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have small := (List.getElem?_eq_some_iff.mp hit).choose.trans_le b.selection.system.rows.property
  obtain ⟨i,rfl⟩ : ∃ i : Usize, i.val = j := ⟨Usize.ofNatCore j (by
    have := Nat.two_pow_pos System.Platform.numBits
    simp [Usize.max,Usize.numBits] at small ⊢
    omega),rfl⟩
  exact (saved x f unique).low i row hit

private theorem pass (x : Run b) (f : Roles.Inputs) (unique : b.facts.recovered.entries.val = []) :
    Pass (Here x.picked) x.picked.nodes.val.length (fun _ => True) x.picked b.program b.map := by
  obtain ⟨base,blank⟩ := rewrite_start x
  exact applied_pass base blank (fun _ _ => row_bounds x f unique) (fun _ _ _ => trivial) x.rewrite

structure Returned (x : Run b) : Prop where
  view : View x.picked ⟨b.scopes,b.facts,x.map⟩ b.program ⟨b.scopes,b.facts,b.map⟩
  holds : Holds x.map b.map
  patterns : b.program.patterns = x.picked.patterns
  stable : Access.Placement.Stable x.picked b.program
  body : ∀ (i : graph.Instance) a, b.program.bodies.val[i.val]? = some a →
    Roles.closed a.kind = true → ∃ z, x.picked.bodies.val[i.val]? = some z ∧ z.kind = a.kind ∧
      z.assignment = a.assignment ∧ containsRows b.program a.output (output b.program i)

theorem returned_frame (x : Run b) (f : Roles.Inputs) (unique : b.facts.recovered.entries.val = []) :
    Returned x := by
  have ok := inside x
  have pass' := pass x f unique
  obtain ⟨stable,nodes,patterns,holds,_⟩ := rewrite_addresses x.rewrite x.complete (prior x) (targets x)
  obtain ⟨start,final,_⟩ := x.bounds
  refine ⟨⟨pass'.longer,present x unique,fun low => start.present final unique
    (Nat.lt_of_lt_of_le low nodes.length_le)⟩,holds,patterns,stable,?_⟩
  intro i a hit closed
  have low := (List.getElem?_eq_some_iff.mp hit).choose
  rw [stable.fixed.length] at low
  obtain ⟨z,read⟩ : ∃ z, x.picked.bodies.val[i.val]? = some z := ⟨_,List.getElem?_eq_getElem low⟩
  have kind : z.kind = a.kind := by
    rcases pass'.kinds _ _ _ read hit with eq | ⟨_,_,_,changed⟩
    · exact eq.symm
    rw [changed] at closed
    cases closed
  have same := congrArg (fun xs => xs[i.val]?) stable.fixed.bodies
  simp only [List.getElem?_map,hit,read,Option.map_some,Option.some.injEq,Access.Placement.mark,
    Prod.mk.injEq] at same
  refine ⟨z,read,kind,same.1.symm,?_⟩
  have old := ok.bodies z (List.mem_of_getElem? read)
  have row : ∀ r : graph.Rows, r.val < x.picked.rows.val.length →
      SourceRecording.Row (Here x.picked) x.picked.nodes.val.length Shut x.picked r := by
    intro r low
    exact ⟨not_false,_,List.getElem?_eq_getElem low,fun n mem =>
      .old (ok.rows _ (List.getElem_mem low) n mem)⟩
  have sound : Sound (Here x.picked) x.picked.nodes.val.length x.picked z := by
    refine ⟨row _ old.1,row _ old.2.1,?_⟩
    intro n p q changed
    rw [← kind,changed] at closed
    cases closed
  obtain ⟨_,vec,atVec,_⟩ := (pass'.sound i.val z a read hit sound).output
  exact ⟨vec,atVec,by simp [output,hit,atVec]⟩

end RustM4.Configured.SourceWrittenSurvey
