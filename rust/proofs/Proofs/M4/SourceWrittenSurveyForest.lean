import Proofs.M4.SourceWrittenSurveyToken

/-! Sources which are reachable from the written rows. The parent
assignment comes from discovery. Names set aside for a dot have a
different invariant, since discovery need not follow a fallback. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership SourceImage.Discovery
open SourceSettling (Sole)
open Context (Must)

structure Forest (b : graph.Graph) where
  up : Parent
  aside : Nat → Prop
  main : graph.Node → Prop
  safe : Apart.Safe b aside
  branches : ∀ n, main n → ∀ e es, b.nodes.val[n.val]? = some e → children b e.term = some es →
    (es.flatMap SourceImage.Discovery.target).Nodup ∧ ∀ x ∈ es, x.2 ≠ .inr .Fallback →
      main x.1 ∧ up x.1 = some (.row n)

namespace Forest

variable {b : graph.Graph} {n : graph.Node} {e : graph.Expression}
    {es : List Address} {d : Forest b}

def Side (d : Forest b) (n : graph.Node) := d.aside n.val

def Here (d : Forest b) (n : graph.Node) : Prop :=
  ¬ d.Side n → d.main n ∧ ∃ p, Line d.up n p

noncomputable def cost (d : Forest b) (k : Key) (n : graph.Node) := fee d.up d.aside k n

theorem shape (d : Forest b) (read : b.nodes.val[n.val]? = some e)
    (edges : children b e.term = some es) :
    ∀ x ∈ es, (d.Side x.1 → Must (d.Side n) x) ∧ (d.Side n → d.Side x.1) ∧
      (x.2 = .inr .Fallback → d.Side x.1) := by
  have ok := d.safe.nodes _ _ read
  have args {v : alloc.vec.Vec graph.Node} {r : Nat} (hit : b.rows.val[r]? = some v) :
      ∀ x ∈ arguments v.val, ¬d.Side x.1 ∧ x.2 ≠ .inr .Fallback := by
    intro x found
    have mem : x.1 ∈ v.val := by rw [←SourceChoosing.arguments_fst v.val]; exact List.mem_map_of_mem found
    refine ⟨(d.safe.rows _ (List.mem_of_getElem? hit) _ mem).2,?_⟩
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp found
    simp
  cases eq : e.term <;> rw [eq] at ok edges <;> simp only [Apart.Form] at ok
  case Grace =>
    cases Option.some.inj edges
    simp [Side,Must,tagged,ok.2]
  case Call =>
    obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp edges
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [Must,Side,tagged,ok]
    exact ⟨fun h => ((args hit _ mem).1 h).elim,fun h => (ok h).elim,
      fun h => ((args hit _ mem).2 h).elim⟩
  case Dot a word site rows f =>
    cases rows with
    | none =>
      cases Option.some.inj edges
      simp [Side,Must,tagged,ok.1,ok.2.1.2,ok.2.2]
    | some r =>
      obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp edges
      intro x mem
      simp only [List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      · simp [Side,Must,tagged,ok.1,ok.2.1.2]
      · simp [Side,Must,tagged,ok.1,ok.2.2]
      exact ⟨fun h => ((args hit _ mem).1 h).elim,fun h => (ok.1 h).elim,
        fun h => ((args hit _ mem).2 h).elim⟩
  case Capture | List =>
    obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp edges
    intro x mem
    obtain ⟨_,seen,rfl⟩ := List.mem_map.mp mem
    exact ⟨fun h => ((d.safe.rows _ (List.mem_of_getElem? hit) _ seen).2 h).elim,
      fun h => (ok h).elim,nofun⟩
  case Select | Comparison =>
    obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp edges
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨fun h => (ok.2.2 h).elim,fun h => (ok.1 h).elim,nofun⟩
    obtain ⟨_,seen,rfl⟩ := List.mem_map.mp mem
    first
    | exact ⟨fun h => ((d.safe.rows _ (List.mem_of_getElem? hit) _ seen).2 h).elim,
        fun h => (ok.1 h).elim,nofun⟩
    | exact ⟨fun h => ((d.safe.links _ (List.mem_of_getElem? hit) _ seen).2 h).elim,
        fun h => (ok.1 h).elim,nofun⟩
  case Binary =>
    cases Option.some.inj edges
    simp [Side,Must,tagged,ok.1,ok.2.1.2,ok.2.2.2]
  case Unary | Spread =>
    cases Option.some.inj edges
    simp [Side,Must,tagged,ok.1,ok.2.2]
  all_goals cases Option.some.inj edges; simp

theorem parts (here : d.Here n) (read : b.nodes.val[n.val]? = some e)
    (edges : children b e.term = some es) : ∀ x ∈ es, d.Here x.1 := by
  intro x hit free
  have form := d.shape read edges x hit
  obtain ⟨main,p,line⟩ := here (mt form.2.1 free)
  obtain ⟨ok,parent⟩ := (d.branches n main e es read edges).2 x hit (mt form.2.2 free)
  exact ⟨ok,_,.next line parent⟩

theorem pay (here : d.Here n) (read : b.nodes.val[n.val]? = some e)
    (edges : children b e.term = some es) (k : Key) :
    (es.map fun x => d.cost k x.1).sum ≤ d.cost k n ∧
      (k.1 = n → ¬d.Side n → 1 + (es.map fun x => d.cost k x.1).sum ≤ d.cost k n) := by
  by_cases side : d.Side n
  · have zero : (es.map fun x => d.cost k x.1).sum = 0 := by
      apply List.sum_eq_zero
      intro a hit
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      exact no_fee fun yes => yes.1 ((d.shape read edges x mem).2.1 side)
    exact ⟨by rw [zero]; omega,fun _ no => (no side).elim⟩
  obtain ⟨main,p,line⟩ := here side
  obtain ⟨once,own⟩ := d.branches _ main e es read edges
  have each : ∀ a ∈ es, ¬d.aside a.1.val →
      d.up a.1 = some (.row n) ∧ a.2 ≠ .inr .Fallback := by
    intro a hit free
    have non := mt (d.shape read edges _ hit).2.2 free
    exact ⟨(own _ hit non).2,non⟩
  obtain ⟨le,stop⟩ := fund_children (k := k) once each side
  refine ⟨le,fun eq _ => ?_⟩
  unfold cost
  rw [stop eq,credit side line eq]

end Forest

end RustM4.Configured.SourceWrittenSurvey
