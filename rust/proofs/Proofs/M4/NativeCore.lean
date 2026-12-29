import Proofs.M4.NativeRoster

/-! The load directive follows the standard builtins. The next fresh
body is the Math namespace, whose declaration precedes every alias. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Lowering RustM2.Encoding

variable {g h t : graph.Graph} {i owner root : graph.Instance}
  {m d : graph.Member} {ids : List Choice}

structure CoreMembers (g : graph.Graph) (owner : graph.Instance) (d : graph.Member)
    (ids : List Choice) (i : graph.Instance) : Prop where
  names : List.Forall₂ (Offers g owner) standard ids
  directive : Offers g owner (plain "load" ["url"] .Load) (d,i)
  top : Native g owner .Namespace [] (ids.map Prod.fst ++ [d])
  roster : Roster g (owner::i::ids.map Prod.snd)

theorem CoreMembers.start (entry : Native g owner .Namespace [] [])
    (valid : owner.val < g.bodies.val.length)
    (builtins : Series g h owner standard ids) (pos : i.val = h.bodies.val.length)
    (step : AddedTo h t owner [d])
    (load : Offers t owner (plain "load" ["url"] .Load) (d,i)) :
    CoreMembers t owner d ids i := by
  have one : Roster g [owner] := ⟨by simp,by simpa using valid⟩
  have roster := one.append builtins.distinct builtins.delta.length
  have prior : Native h owner .Namespace [] (ids.map Prod.fst) := builtins.delta.own _ entry
  refine ⟨transfer builtins.present ?_,load,step.own _ prior,roster.insert pos (visible load)⟩
  intro x b mem offer
  refine step.still offer ?_
  have := (builtins.distinct.inside b.2 (List.mem_map_of_mem mem)).1
  intro eq
  rw [eq] at this
  omega

structure WithMath (g : graph.Graph) (owner root : graph.Instance) (d m : graph.Member)
    (ids : List Choice) (i : graph.Instance) : Prop where
  names : List.Forall₂ (Offers g owner) standard ids
  directive : Offers g owner (plain "load" ["url"] .Load) (d,i)
  declaration : SourceImage.Declares g owner (units "Math") m root
  top : Native g owner .Namespace [] (ids.map Prod.fst ++ [d,m])
  group : Native g root .Namespace [] []
  roster : Roster g (owner::root::i::ids.map Prod.snd)

theorem CoreMembers.math (core : CoreMembers g owner d ids i)
    (pos : root.val = g.bodies.val.length) (lt : root.val < h.bodies.val.length)
    (step : AddedTo g h owner [m]) (ns : Native h root .Namespace [] [])
    (member : SourceImage.Declares h owner (units "Math") m root) :
    WithMath h owner root d m ids i := by
  obtain ⟨absent,_⟩ := List.nodup_cons.mp core.roster.unique
  obtain ⟨ne,out⟩ := not_or.mp (mt List.mem_cons.mpr absent)
  refine ⟨transfer core.names ?_,step.still core.directive (Ne.symm ne),member,?_,ns,
    core.roster.insert pos lt⟩
  · intro x b mem offer
    exact step.still offer (fun eq => out (by rw [←eq];exact List.mem_map_of_mem mem))
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using step.own _ core.top

end RustM4.SourceImage.Allocation
