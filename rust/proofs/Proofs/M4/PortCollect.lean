import Proofs.M4.PortBody
import Proofs.M4.RootBody

/-! Charges can stop a body visit early. Every body or holder actually
reached has an address in the graph, and therefore an initial reader in
the flow. The same remains true after later blocks extend the table. -/

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root

variable {g : graph.Graph} {id : graph.Instance}
  (s : scope.Scopes) (facts : «structure».Facts) (map : overlay.Map)

private theorem located {a : graph.Algorithm} (run : graph.Graph.body g id = .ok a) :
    id.val < g.bodies.val.length := by
  by_contra bad
  simp [graph.Graph.body,fetch,List.getElem?_eq_none (Nat.le_of_not_gt bad)] at run

private theorem holder (atSite : id.val < g.bodies.val.length) (target : graph.Instance) :
    ∀ it x, Checks g target x (exposure.collect.Flow.collect_loop0_loop0_loop0 it x g
      s.levels s.order s.earlier s.start s.regions s.unused s.sites s.properties
      s.captures s.inferred s.excluded s.indexed s.module_reads facts map id target) := by
  apply exposure.collect.Flow.collect_loop0_loop0_loop0.fixpoint_induct g s.levels s.order s.earlier s.start
    s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads facts map id target
    (motive := fun loop => ∀ it x, Checks g target x (loop it x))
  · frame_admissible
  · intro step ih it x
    dsimp only
    repeat' first | apply ih | apply Ports.expression s facts map atSite | check_step

abbrev StaysSafe (g : graph.Graph) (x : Flow) (call : Result Flow) :=
  Returns (fun z => Safe g x → Safe g z) call

private theorem assignments (atSite : id.val < g.bodies.val.length) :
    ∀ it x, StaysSafe g x (Root.holders it x g s facts map id) := by
  unfold Root.holders
  apply exposure.collect.Flow.collect_loop0_loop0.fixpoint_induct g s.levels s.order s.earlier s.start
    s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads facts map id
    (motive := fun loop => ∀ it x, StaysSafe g x (loop it x))
  · frame_admissible
  · intro loop ih it x z run safe
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact safe
    | some m =>
      obtain ⟨p,_,run⟩ := returned run
      obtain ⟨_,get,run⟩ := returned run
      obtain ⟨⟨j,b⟩,_,run⟩ := returned run
      cases b with
      | false => exact ih j x z run safe
      | true =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨it',_,run⟩ := returned run
        obtain ⟨y,step,run⟩ := returned run
        have valid : Inside x p.body := lt_of_lt_of_le (located get) safe.floor
        have more := holder s facts map atSite p.body it' x y step safe valid
        exact ih j y z run more.safe

private theorem bodies (g : graph.Graph) (root : graph.Instance) :
    ∀ it x, StaysSafe g x (later it x g s facts map root) := by
  unfold later
  apply exposure.collect.Flow.collect_loop0.fixpoint_induct g s.levels s.order s.earlier s.start
    s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads facts map (some root)
    (motive := fun loop => ∀ it x, StaysSafe g x (loop it x))
  · frame_admissible
  · intro loop ih it x z run safe
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact safe
    | some site =>
      obtain ⟨⟨b,m⟩,_,run⟩ := returned run
      have bill : Progress g x {x with clock := m} := same safe rfl rfl rfl
      cases b with
      | false => cases Result.ok_injective run; exact bill.safe
      | true =>
        obtain ⟨y,visit,run⟩ := returned run
        obtain ⟨_,get,run⟩ := returned run
        obtain ⟨it',_,run⟩ := returned run
        obtain ⟨u,step,run⟩ := returned run
        have valid : Inside x site := lt_of_lt_of_le (located get) safe.floor
        have move := Ports.body (g := g) (id := site) s facts map _ (some root)
          y visit bill.safe valid
        have more := assignments s facts map (located get) it' y u step move.safe
        exact ih j u z run more

theorem collected {s : scope.Scopes} {facts : «structure».Facts} {map : overlay.Map}
    {x y : Flow} (plan : Planned g.bodies.val.length x)
    (len : x.levels.links.val.length = g.bodies.val.length)
    (run : exposure.collect.Flow.collect x g s facts map (some id) = .ok y) : Links y := by
  unfold exposure.collect.Flow.collect at run
  obtain ⟨it,_,call⟩ := returned run
  exact (bodies s facts map g id it x y call (planned plan len)).toLinks

end RustM4.Access.Ports
