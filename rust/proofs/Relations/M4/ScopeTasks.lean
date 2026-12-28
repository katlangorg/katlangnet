import Relations.M4.Outer

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

def outputTask (id : graph.Instance) (r : scope.Row) : scope.Task :=
  .Visit r.value ⟨id,none,r.position,r.container,false,false⟩

def openTask (id : graph.Instance) (n : graph.Node) : scope.Task :=
  .Visit n ⟨id,none,.Open,id,true,false⟩

def branchTask (family parent : graph.Instance) (i : Usize) (arm : graph.Arm) : scope.Task :=
  .Enter ⟨arm.body,parent,.Arm family i,arm.patterns⟩

def propertyTask (g : graph.Graph) (id : graph.Instance) (m : graph.Member) : Option scope.Task := do
  let p ← g.members.val[m.val]?
  let a ← g.bodies.val[p.body.val]?
  if (beforeAssignment a).isSome then none
  else some (.Enter ⟨p.body,id,.Member m,a.parameters⟩)

def BranchTasks (family parent : graph.Instance) (arms : List graph.Arm) (ts : List scope.Task) :=
  ts.length = arms.length ∧ ∀ (i : Usize) arm, arms[i.val]? = some arm →
    ts[i.val]? = some (branchTask family parent i arm)

def orderTasks (g : graph.Graph) (id : graph.Instance) (opens : List graph.Node)
    (members : List graph.Member) (rows : List scope.Row) :=
  opens.map (openTask id) ++ members.filterMap (propertyTask g id) ++ rows.map (outputTask id)

end RustM4.Ownership
