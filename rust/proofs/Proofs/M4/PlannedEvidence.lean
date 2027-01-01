import Generated.KatlangKernel

/-! The declarations of the detection reports that the planned changes of the
Rust kernel change, and everything that calls them. The same translator wrote
them from a changed copy of the kernel. With these changes the evidence for a
report has a meter of its own with the limits of the operation. A report whose
evidence does not fit is not written, and the operation then stops with this
limit. This file goes away when the extraction is renewed. Until then
`Reports.detects` stands for `Reports.detection`. -/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace katlang_kernel.planned

structure structure.gain.Uses where
  seen : scope.Index Unit
  by_name : scope.Index Std.Usize
  edges : alloc.vec.Vec ((Option graph.Node) × (Option Std.Usize))
  by_provider : scope.Index Std.Usize
  targets : alloc.vec.Vec (graph.Node × (Option Std.Usize))
  meter : budget.Meter

structure structure.gain.Gains where
  free : structure.gain.Evidence
  behind : structure.gain.Evidence
  uses : structure.gain.Uses

structure reports.detection.State where
  work : walk.Pending reports.detection.Step
  seen : scope.Index Unit
  gains : structure.gain.Gains
  decided : Bool

def structure.gain.Uses.first_target
  (self : structure.gain.Uses) (id : graph.Instance)
  (provider : graph.Instance) :
  Result (Option Std.Usize)
  := do
  let o ← scope.Index.get self.by_provider id provider
  match o with
  | none => ok none
  | some _ => ok o

def structure.gain.Uses.first_use
  (self : structure.gain.Uses) (id : graph.Instance) («name» : graph.Name) :
  Result (Option Std.Usize)
  := do
  let o ← scope.Index.get self.by_name id «name»
  match o with
  | none => ok none
  | some _ => ok o

@[rust_loop]
def structure.gain.Uses.index_loop
  (iter : core.slice.iter.Iter graph.Node) (i : scope.Index Unit)
  (i1 : scope.Index Std.Usize)
  (v : alloc.vec.Vec ((Option graph.Node) × (Option Std.Usize)))
  (i2 : scope.Index Std.Usize)
  (v1 : alloc.vec.Vec (graph.Node × (Option Std.Usize))) (m : budget.Meter)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (i3 : Std.Usize) :
  Result ((scope.Index Std.Usize) × (alloc.vec.Vec ((Option graph.Node) ×
    (Option Std.Usize))) × (scope.Index Std.Usize) × (alloc.vec.Vec
    (graph.Node × (Option Std.Usize))))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (i1, v, i2, v1)
  | some n =>
    let o1 ← scope.Scopes.site scopes n
    match o1 with
    | none =>
      structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes facts i3
    | some site =>
      let b ←
        match site.position with
        | walk.Position.Open => ok true
        | walk.Position.Output _ => ok false
        | walk.Position.Assignment => ok false
        | walk.Position.Grace => ok false
        | walk.Position.Callee => ok false
        | walk.Position.Argument _ => ok false
        | walk.Position.Receiver => ok false
        | walk.Position.Fallback => ok false
        | walk.Position.Selected => ok false
        | walk.Position.Selector => ok false
        | walk.Position.Item => ok false
        | walk.Position.Operand => ok false
        | walk.Position.Expanded => ok false
      if b
      then
        let r ← structure.Facts.reference facts n
        match r.open with
        | structure.Open.Pending =>
          if site.in_open
          then
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          else
            let e ← graph.Graph.expr arena n
            match e.term with
            | graph.Term.Number _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Text _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Boolean _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Empty =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Read key =>
              let edge ← structure.fallback arena scopes n
              let b1 ← structure.gain.can_promote facts key edge
              if b1
              then
                let before ←
                  structure.gain.Uses.first_use
                    {
                      seen := i,
                      by_name := i1,
                      edges := v,
                      by_provider := i2,
                      targets := v1,
                      meter := m
                    } i3 key
                let i4 := alloc.vec.Vec.len v
                let i5 ← scope.Index.replace i1 i3 key i4
                let v2 ← alloc.vec.Vec.push v (edge, before)
                structure.gain.Uses.index_loop iter1 i i5 v2 i2 v1 m arena
                  scopes facts i3
              else
                structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena
                  scopes facts i3
            | graph.Term.Parameter _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Hole =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Grace _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Block _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Capture _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.List _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Call _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Dot _ _ _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Select _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Spread _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Unary _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Binary _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Comparison _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
        | structure.Open.Invalid =>
          if site.in_open
          then
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          else
            let e ← graph.Graph.expr arena n
            match e.term with
            | graph.Term.Number _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Text _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Boolean _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Empty =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Read key =>
              let edge ← structure.fallback arena scopes n
              let b1 ← structure.gain.can_promote facts key edge
              if b1
              then
                let before ←
                  structure.gain.Uses.first_use
                    {
                      seen := i,
                      by_name := i1,
                      edges := v,
                      by_provider := i2,
                      targets := v1,
                      meter := m
                    } i3 key
                let i4 := alloc.vec.Vec.len v
                let i5 ← scope.Index.replace i1 i3 key i4
                let v2 ← alloc.vec.Vec.push v (edge, before)
                structure.gain.Uses.index_loop iter1 i i5 v2 i2 v1 m arena
                  scopes facts i3
              else
                structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena
                  scopes facts i3
            | graph.Term.Parameter _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Hole =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Grace _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Block _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Capture _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.List _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Call _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Dot _ _ _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Select _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Spread _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Unary _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Binary _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Comparison _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
        | structure.Open.Parameter _ =>
          if site.in_open
          then
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          else
            let e ← graph.Graph.expr arena n
            match e.term with
            | graph.Term.Number _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Text _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Boolean _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Empty =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Read key =>
              let edge ← structure.fallback arena scopes n
              let b1 ← structure.gain.can_promote facts key edge
              if b1
              then
                let before ←
                  structure.gain.Uses.first_use
                    {
                      seen := i,
                      by_name := i1,
                      edges := v,
                      by_provider := i2,
                      targets := v1,
                      meter := m
                    } i3 key
                let i4 := alloc.vec.Vec.len v
                let i5 ← scope.Index.replace i1 i3 key i4
                let v2 ← alloc.vec.Vec.push v (edge, before)
                structure.gain.Uses.index_loop iter1 i i5 v2 i2 v1 m arena
                  scopes facts i3
              else
                structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena
                  scopes facts i3
            | graph.Term.Parameter _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Hole =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Grace _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Block _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Capture _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.List _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Call _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Dot _ _ _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Select _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Spread _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Unary _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Binary _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Comparison _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
        | structure.Open.Missing _ =>
          if site.in_open
          then
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          else
            let e ← graph.Graph.expr arena n
            match e.term with
            | graph.Term.Number _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Text _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Boolean _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Empty =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Read key =>
              let edge ← structure.fallback arena scopes n
              let b1 ← structure.gain.can_promote facts key edge
              if b1
              then
                let before ←
                  structure.gain.Uses.first_use
                    {
                      seen := i,
                      by_name := i1,
                      edges := v,
                      by_provider := i2,
                      targets := v1,
                      meter := m
                    } i3 key
                let i4 := alloc.vec.Vec.len v
                let i5 ← scope.Index.replace i1 i3 key i4
                let v2 ← alloc.vec.Vec.push v (edge, before)
                structure.gain.Uses.index_loop iter1 i i5 v2 i2 v1 m arena
                  scopes facts i3
              else
                structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena
                  scopes facts i3
            | graph.Term.Parameter _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Hole =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Grace _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Block _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Capture _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.List _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Call _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Dot _ _ _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Select _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Spread _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Unary _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Binary _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Comparison _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
        | structure.Open.Private _ =>
          if site.in_open
          then
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          else
            let e ← graph.Graph.expr arena n
            match e.term with
            | graph.Term.Number _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Text _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Boolean _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Empty =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Read key =>
              let edge ← structure.fallback arena scopes n
              let b1 ← structure.gain.can_promote facts key edge
              if b1
              then
                let before ←
                  structure.gain.Uses.first_use
                    {
                      seen := i,
                      by_name := i1,
                      edges := v,
                      by_provider := i2,
                      targets := v1,
                      meter := m
                    } i3 key
                let i4 := alloc.vec.Vec.len v
                let i5 ← scope.Index.replace i1 i3 key i4
                let v2 ← alloc.vec.Vec.push v (edge, before)
                structure.gain.Uses.index_loop iter1 i i5 v2 i2 v1 m arena
                  scopes facts i3
              else
                structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena
                  scopes facts i3
            | graph.Term.Parameter _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Hole =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Grace _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Block _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Capture _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.List _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Call _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Dot _ _ _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Select _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Spread _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Unary _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Binary _ _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
            | graph.Term.Comparison _ _ =>
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
        | structure.Open.Provider provider =>
          let before ←
            structure.gain.Uses.first_target
              {
                seen := i,
                by_name := i1,
                edges := v,
                by_provider := i2,
                targets := v1,
                meter := m
              } i3 provider
          let i4 := alloc.vec.Vec.len v1
          let i5 ← scope.Index.replace i2 i3 provider i4
          let v2 ← alloc.vec.Vec.push v1 (n, before)
          structure.gain.Uses.index_loop iter1 i i1 v i5 v2 m arena scopes
            facts i3
      else
        if site.in_open
        then
          structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
            facts i3
        else
          let e ← graph.Graph.expr arena n
          match e.term with
          | graph.Term.Number _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Text _ _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Boolean _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Empty =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Read key =>
            let edge ← structure.fallback arena scopes n
            let b1 ← structure.gain.can_promote facts key edge
            if b1
            then
              let before ←
                structure.gain.Uses.first_use
                  {
                    seen := i,
                    by_name := i1,
                    edges := v,
                    by_provider := i2,
                    targets := v1,
                    meter := m
                  } i3 key
              let i4 := alloc.vec.Vec.len v
              let i5 ← scope.Index.replace i1 i3 key i4
              let v2 ← alloc.vec.Vec.push v (edge, before)
              structure.gain.Uses.index_loop iter1 i i5 v2 i2 v1 m arena scopes
                facts i3
            else
              structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
                facts i3
          | graph.Term.Parameter _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Hole =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Grace _ _ _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Block _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Capture _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.List _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Call _ _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Dot _ _ _ _ _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Select _ _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Spread _ _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Unary _ _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Binary _ _ _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
          | graph.Term.Comparison _ _ =>
            structure.gain.Uses.index_loop iter1 i i1 v i2 v1 m arena scopes
              facts i3
partial_fixpoint

def structure.gain.Uses.index
  (self : structure.gain.Uses) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (id : graph.Instance) :
  Result structure.gain.Uses
  := do
  let (b, i) ← scope.Index.insert self.seen id 0#usize ()
  if b
  then
    let l ← scope.Scopes.level scopes id
    let s := alloc.vec.Vec.deref l.occurrences
    let iter ← core.slice.Slice.iter s
    let (i1, v, i2, v1) ←
      structure.gain.Uses.index_loop iter i self.by_name self.edges
        self.by_provider self.targets self.meter arena scopes facts id
    ok
      {
        self
          with
          seen := i,
          by_name := i1,
          edges := v,
          by_provider := i2,
          targets := v1
      }
  else ok { self with seen := i }

def structure.gain.Evidence.support
  (self : structure.gain.Evidence) (id : Std.Usize)
  (needs : Slice structure.gain.Check) (meter : budget.Meter) :
  Result (structure.gain.Evidence × budget.Meter)
  := do
  let i := Slice.len needs
  let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
  let (b, meter1) ← budget.Meter.allocate meter i1
  if b
  then
    let reason := alloc.vec.Vec.len self.reasons
    let iter ← core.slice.Slice.iter needs
    let (i2, i3, i4, i5, v, v1, p, p1, remaining) ←
      structure.gain.Evidence.support_loop iter self.absent self.bound
        self.rows self.supplied self.claims self.reasons self.todo self.ready
        reason 0#usize
    if remaining = 0#usize
    then
      let self1 ←
        structure.gain.Evidence.establish
          {
            absent := i2,
            bound := i3,
            rows := i4,
            supplied := i5,
            claims := v,
            reasons := v1,
            todo := p,
            ready := p1
          } id
      ok (self1, meter1)
    else
      let v2 ←
        alloc.vec.Vec.push v1 ({ claim := id, remaining } :
          structure.gain.Reason)
      ok
        ({
           absent := i2,
           bound := i3,
           rows := i4,
           supplied := i5,
           claims := v,
           reasons := v2,
           todo := p,
           ready := p1
         }, meter1)
  else ok (self, meter1)

@[rust_loop]
def structure.gain.Facts.offers_at_loop0_loop0
  (self : structure.Facts) (arena : graph.Graph) (scopes : scope.Scopes)
  (uses : structure.gain.Uses) (proof : structure.gain.Evidence)
  (claim : Std.Usize) («at» : graph.Instance) (supplied : Bool)
  (next : Option Std.Usize) :
  Result (structure.gain.Uses × structure.gain.Evidence × Bool)
  := do
  let b ← structure.gain.Evidence.known proof claim
  if b
  then ok (uses, proof, supplied)
  else
    match next with
    | none => ok (uses, proof, supplied)
    | some index =>
      let s := alloc.vec.Vec.deref uses.targets
      let o ←
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (graph.Node
          × (Option Std.Usize))) s index
      match o with
      | none => ok (uses, proof, supplied)
      | some p =>
        let (target, following) := p
        let (b1, m) ← budget.Meter.spend uses.meter 1#usize
        if b1
        then
          let l ← scope.Scopes.level scopes «at»
          if l.region = 0#usize
          then
            let s1 :=
              alloc.vec.Vec.deref (alloc.vec.Vec.new structure.gain.Check)
            let (proof1, m1) ←
              structure.gain.Evidence.support proof claim s1 m
            structure.gain.Facts.offers_at_loop0_loop0 self arena scopes
              { uses with meter := m1 } proof1 claim «at» true following
          else
            let (b2, needs) ←
              structure.gain.Facts.fixed_route self arena scopes «at» target
                false (alloc.vec.Vec.new structure.gain.Check)
            if b2
            then
              let s1 := alloc.vec.Vec.deref needs
              let (proof1, m1) ←
                structure.gain.Evidence.support proof claim s1 m
              structure.gain.Facts.offers_at_loop0_loop0 self arena scopes
                { uses with meter := m1 } proof1 claim «at» true following
            else
              structure.gain.Facts.offers_at_loop0_loop0 self arena scopes
                { uses with meter := m } proof claim «at» true following
        else ok ({ uses with meter := m }, proof, supplied)
partial_fixpoint

@[rust_loop]
def structure.gain.Facts.offers_at_loop0
  (self : structure.Facts) (arena : graph.Graph) (scopes : scope.Scopes)
  (uses : structure.gain.Uses) (proof : structure.gain.Evidence)
  (claim : Std.Usize) («at» : graph.Instance) («name» : graph.Name)
  (supplied : Bool) (i : Std.Usize) («end» : Std.Usize) :
  Result (Bool × structure.gain.Uses × structure.gain.Evidence)
  := do
  let b ← structure.gain.Evidence.known proof claim
  if b
  then ok (supplied, uses, proof)
  else
    if i < «end»
    then
      let (b1, m) ← budget.Meter.spend uses.meter 1#usize
      if b1
      then
        let o ← structure.opens.Facts.candidate self «at» «name» i
        match o with
        | none =>
          let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
          structure.gain.Facts.offers_at_loop0 self arena scopes
            { uses with meter := m } proof claim «at» «name» supplied i1
            «end»
        | some provider =>
          let o1 ←
            structure.Facts.public_member self arena scopes provider «name»
          let b2 := core.option.Option.is_some o1
          if b2
          then
            let uses1 ←
              structure.gain.Uses.index { uses with meter := m } arena scopes
                self «at»
            let next ← structure.gain.Uses.first_target uses1 «at» provider
            let (uses2, proof1, supplied1) ←
              structure.gain.Facts.offers_at_loop0_loop0 self arena scopes
                uses1 proof claim «at» supplied next
            let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
            structure.gain.Facts.offers_at_loop0 self arena scopes uses2 proof1
              claim «at» «name» supplied1 i1 «end»
          else
            let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
            structure.gain.Facts.offers_at_loop0 self arena scopes
              { uses with meter := m } proof claim «at» «name» supplied i1
              «end»
      else ok (supplied, { uses with meter := m }, proof)
    else ok (supplied, uses, proof)
partial_fixpoint

def structure.gain.Facts.offers_at
  (self : structure.Facts) (arena : graph.Graph) (scopes : scope.Scopes)
  (uses : structure.gain.Uses) (proof : structure.gain.Evidence)
  (request : (Std.Usize × graph.Instance × graph.Name)) :
  Result (Bool × structure.gain.Uses × structure.gain.Evidence)
  := do
  let (claim, «at», «name») := request
  let «end» ← structure.opens.Facts.breadth self «at» «name»
  structure.gain.Facts.offers_at_loop0 self arena scopes uses proof claim
    «at» «name» false 0#usize «end»

@[rust_loop]
def structure.gain.Facts.supplies_loop
  (self : structure.Facts) (arena : graph.Graph) (scopes : scope.Scopes)
  (uses : structure.gain.Uses) (proof : structure.gain.Evidence)
  (claim : Std.Usize) («name» : graph.Name) (cursor : Option graph.Instance)
  (supplied : Bool) :
  Result (Bool × structure.gain.Uses × structure.gain.Evidence)
  := do
  let b ← structure.gain.Evidence.known proof claim
  if b
  then ok (supplied, uses, proof)
  else
    match cursor with
    | none => ok (supplied, uses, proof)
    | some «at» =>
      let (b1, m) ← budget.Meter.spend uses.meter 1#usize
      if b1
      then
        let (b2, uses1, proof1) ←
          structure.gain.Facts.offers_at self arena scopes
            { uses with meter := m } proof (claim, «at», «name»)
        let supplied1 ← if b2
                          then ok true
                          else ok supplied
        let l ← scope.Scopes.level scopes «at»
        structure.gain.Facts.supplies_loop self arena scopes uses1 proof1 claim
          «name» l.parent supplied1
      else ok (supplied, { uses with meter := m }, proof)
partial_fixpoint

def structure.gain.Facts.supplies
  (self : structure.Facts) (arena : graph.Graph) (scopes : scope.Scopes)
  (uses : structure.gain.Uses) (proof : structure.gain.Evidence)
  (request : (Std.Usize × graph.Instance × graph.Name)) :
  Result (Bool × structure.gain.Uses × structure.gain.Evidence)
  := do
  let (claim, id, «name») := request
  structure.gain.Facts.supplies_loop self arena scopes uses proof claim
    «name» (some id) false

@[rust_loop]
def structure.gain.Evidence.check_uses_loop
  (next : Option Std.Usize) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (uses : structure.gain.Uses) (id : graph.Instance)
  (bound : Bool) (supplied : Bool) (needs : alloc.vec.Vec structure.gain.Check)
  (certain : Bool) (stable : Bool) :
  Result (structure.gain.Uses × (alloc.vec.Vec structure.gain.Check) × Bool
    × Bool)
  := do
  match next with
  | none => ok (uses, needs, certain, stable)
  | some index =>
    let s := alloc.vec.Vec.deref uses.edges
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ((Option
        graph.Node) × (Option Std.Usize))) s index
    match o with
    | none => ok (uses, needs, certain, stable)
    | some p =>
      let (edge, following) := p
      let (b, m) ← budget.Meter.spend uses.meter 1#usize
      if b
      then
        match edge with
        | none =>
          structure.gain.Evidence.check_uses_loop none arena scopes facts
            { uses with meter := m } id bound supplied needs bound false
        | some n =>
          let e ← graph.Graph.expr arena n
          match e.term with
          | graph.Term.Number _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Text _ _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Boolean _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Empty =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Read _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Parameter _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Hole =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Grace _ _ _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Block _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Capture _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.List _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Call _ _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Dot receiver _ _ _ _ =>
            let r ← structure.Facts.reference facts n
            if supplied
            then
              let b1 ← structure.gain.keeps_member r.route
              if b1
              then
                if bound
                then
                  let b2 ←
                    structure.deferred.Facts.retains_input facts arena scopes
                      id receiver r.route
                  if b2
                  then
                    structure.gain.Evidence.check_uses_loop none arena scopes
                      facts { uses with meter := m } id bound supplied needs
                      true stable
                  else
                    if stable
                    then
                      let known := alloc.vec.Vec.len needs
                      let (b3, needs1) ←
                        structure.gain.Facts.fixed_route facts arena scopes id
                          receiver false needs
                      if b3
                      then
                        let i := alloc.vec.Vec.len needs1
                        let i1 ← lift (core.num.Usize.saturating_sub i known)
                        let (stable1, m1) ← budget.Meter.allocate m i1
                        structure.gain.Evidence.check_uses_loop following arena
                          scopes facts { uses with meter := m1 } id bound
                          supplied needs1 certain stable1
                      else
                        structure.gain.Evidence.check_uses_loop following arena
                          scopes facts { uses with meter := m } id bound
                          supplied needs1 certain false
                    else
                      structure.gain.Evidence.check_uses_loop following arena
                        scopes facts { uses with meter := m } id bound supplied
                        needs certain stable
                else
                  if stable
                  then
                    let known := alloc.vec.Vec.len needs
                    let (b2, needs1) ←
                      structure.gain.Facts.fixed_route facts arena scopes id
                        receiver false needs
                    if b2
                    then
                      let i := alloc.vec.Vec.len needs1
                      let i1 ← lift (core.num.Usize.saturating_sub i known)
                      let (stable1, m1) ← budget.Meter.allocate m i1
                      structure.gain.Evidence.check_uses_loop following arena
                        scopes facts { uses with meter := m1 } id bound
                        supplied needs1 certain stable1
                    else
                      structure.gain.Evidence.check_uses_loop following arena
                        scopes facts { uses with meter := m } id bound supplied
                        needs1 certain false
                  else
                    structure.gain.Evidence.check_uses_loop following arena
                      scopes facts { uses with meter := m } id bound supplied
                      needs certain stable
              else
                structure.gain.Evidence.check_uses_loop none arena scopes facts
                  { uses with meter := m } id bound supplied needs certain
                  false
            else
              if bound
              then
                let b1 ←
                  structure.deferred.Facts.retains_input facts arena scopes id
                    receiver r.route
                if b1
                then
                  structure.gain.Evidence.check_uses_loop none arena scopes
                    facts { uses with meter := m } id bound supplied needs true
                    stable
                else
                  if stable
                  then
                    let known := alloc.vec.Vec.len needs
                    let (b2, needs1) ←
                      structure.gain.Facts.fixed_route facts arena scopes id
                        receiver false needs
                    if b2
                    then
                      let i := alloc.vec.Vec.len needs1
                      let i1 ← lift (core.num.Usize.saturating_sub i known)
                      let (stable1, m1) ← budget.Meter.allocate m i1
                      structure.gain.Evidence.check_uses_loop following arena
                        scopes facts { uses with meter := m1 } id bound
                        supplied needs1 certain stable1
                    else
                      structure.gain.Evidence.check_uses_loop following arena
                        scopes facts { uses with meter := m } id bound supplied
                        needs1 certain false
                  else
                    structure.gain.Evidence.check_uses_loop following arena
                      scopes facts { uses with meter := m } id bound supplied
                      needs certain stable
              else
                if stable
                then
                  let known := alloc.vec.Vec.len needs
                  let (b1, needs1) ←
                    structure.gain.Facts.fixed_route facts arena scopes id
                      receiver false needs
                  if b1
                  then
                    let i := alloc.vec.Vec.len needs1
                    let i1 ← lift (core.num.Usize.saturating_sub i known)
                    let (stable1, m1) ← budget.Meter.allocate m i1
                    structure.gain.Evidence.check_uses_loop following arena
                      scopes facts { uses with meter := m1 } id bound supplied
                      needs1 certain stable1
                  else
                    structure.gain.Evidence.check_uses_loop following arena
                      scopes facts { uses with meter := m } id bound supplied
                      needs1 certain false
                else
                  structure.gain.Evidence.check_uses_loop following arena
                    scopes facts { uses with meter := m } id bound supplied
                    needs certain stable
          | graph.Term.Select _ _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Spread _ _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Unary _ _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Binary _ _ _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
          | graph.Term.Comparison _ _ =>
            structure.gain.Evidence.check_uses_loop none arena scopes facts
              { uses with meter := m } id bound supplied needs bound false
      else ok ({ uses with meter := m }, needs, certain, stable)
partial_fixpoint

def structure.gain.Evidence.check_uses
  (self : structure.gain.Evidence) (arena : graph.Graph)
  (scopes : scope.Scopes) (facts : structure.Facts)
  (uses : structure.gain.Uses)
  (request : (Std.Usize × graph.Instance × graph.Name))
  (mode : (Bool × Bool)) :
  Result (structure.gain.Evidence × structure.gain.Uses)
  := do
  let (claim, id, «name») := request
  let (behind, bound) := mode
  let uses1 ← structure.gain.Uses.index uses arena scopes facts id
  let next ← structure.gain.Uses.first_use uses1 id «name»
  let b := core.option.Option.is_none next
  if b
  then
    if bound
    then ok (self, uses1)
    else
      let self1 ← structure.gain.Evidence.establish self claim
      ok (self1, uses1)
  else
    let (self1, uses2, supplied) ←
      if behind
      then
        if bound
        then ok (self, uses1, false)
        else
          do
          let (supplied1, uses3, self2) ←
            structure.gain.Facts.supplies facts arena scopes uses1 self request
          ok (self2, uses3, supplied1)
      else ok (self, uses1, false)
    let stable ←
      if behind
      then ok true
      else scope.deferred.Scopes.fixed_opened scopes id none
    let (uses3, needs, certain, stable1) ←
      structure.gain.Evidence.check_uses_loop next arena scopes facts uses2 id
        bound supplied (alloc.vec.Vec.new structure.gain.Check) false stable
    if certain
    then
      let self2 ← structure.gain.Evidence.establish self1 claim
      ok (self2, uses3)
    else
      if stable1
      then
        let s := alloc.vec.Vec.deref needs
        let (self2, m) ←
          structure.gain.Evidence.support self1 claim s uses3.meter
        ok (self2, { uses3 with meter := m })
      else ok (self1, uses3)

@[rust_loop]
def structure.gain.Evidence.settle_loop1
  (self : structure.gain.Evidence) (arena : graph.Graph)
  (scopes : scope.Scopes) (facts : structure.Facts)
  (uses : structure.gain.Uses) (behind : Bool) :
  Result ((scope.Index Std.Usize) × (scope.Index Std.Usize) × (scope.Index
    Std.Usize) × (scope.Index Std.Usize) × (alloc.vec.Vec
    structure.gain.Claim) × (alloc.vec.Vec structure.gain.Reason) ×
    (walk.Pending (Std.Usize × structure.gain.Check)) × (walk.Pending
    Std.Usize) × structure.gain.Uses)
  := do
  let (o, p) ← walk.Pending.pop self.todo
  match o with
  | none =>
    ok (self.absent, self.bound, self.rows, self.supplied, self.claims,
      self.reasons, p, self.ready, uses)
  | some p1 =>
    let (claim, check) := p1
    match check with
    | structure.gain.Check.Absent id «name» =>
      let (self1, uses1) ←
        structure.gain.Evidence.check_uses { self with todo := p } arena scopes
          facts uses (claim, id, «name») (behind, false)
      structure.gain.Evidence.settle_loop1 self1 arena scopes facts uses1
        behind
    | structure.gain.Check.Bound id «name» =>
      let (self1, uses1) ←
        structure.gain.Evidence.check_uses { self with todo := p } arena scopes
          facts uses (claim, id, «name») (behind, true)
      structure.gain.Evidence.settle_loop1 self1 arena scopes facts uses1
        behind
    | structure.gain.Check.Row id =>
      let o1 ← structure.queries.Facts.lone facts id
      match o1 with
      | none =>
        structure.gain.Evidence.settle_loop1 { self with todo := p } arena
          scopes facts uses behind
      | some row =>
        let (b, dependencies) ←
          structure.gain.Facts.fixed_route facts arena scopes id row true
            (alloc.vec.Vec.new structure.gain.Check)
        if b
        then
          let s := alloc.vec.Vec.deref dependencies
          let (self1, m) ←
            structure.gain.Evidence.support { self with todo := p } claim s
              uses.meter
          structure.gain.Evidence.settle_loop1 self1 arena scopes facts
            { uses with meter := m } behind
        else
          structure.gain.Evidence.settle_loop1 { self with todo := p } arena
            scopes facts uses behind
    | structure.gain.Check.Supplied id «name» =>
      let (_, uses1, self1) ←
        structure.gain.Facts.supplies facts arena scopes uses
          { self with todo := p } (claim, id, «name»)
      structure.gain.Evidence.settle_loop1 self1 arena scopes facts uses1
        behind
partial_fixpoint

def structure.gain.Evidence.settle
  (self : structure.gain.Evidence) (arena : graph.Graph)
  (scopes : scope.Scopes) (facts : structure.Facts)
  (uses : structure.gain.Uses) (behind : Bool)
  (needs : Slice structure.gain.Check) :
  Result (Bool × structure.gain.Evidence × structure.gain.Uses)
  := do
  let i := Slice.len needs
  let (b, m) ← budget.Meter.allocate uses.meter i
  if b
  then
    let iter ← core.slice.Slice.iter needs
    let (self1, roots) ←
      structure.gain.Evidence.settle_loop0 iter self (alloc.vec.Vec.new
        Std.Usize)
    let (i1, i2, i3, i4, v, v1, p, p1, uses1) ←
      structure.gain.Evidence.settle_loop1 self1 arena scopes facts
        { uses with meter := m } behind
    let self2 ←
      structure.gain.Evidence.propagate
        {
          absent := i1,
          bound := i2,
          rows := i3,
          supplied := i4,
          claims := v,
          reasons := v1,
          todo := p,
          ready := p1
        }
    let s := alloc.vec.Vec.deref roots
    let iter1 ← core.slice.Slice.iter s
    let fixed ← structure.gain.Evidence.settle_loop2 iter1 self2 true
    ok (fixed, self2, uses1)
  else ok (false, self, { uses with meter := m })

def structure.gain.Gains.stopped
  (self : structure.gain.Gains) : Result (Option budget.Stop) := do
  ok self.uses.meter.failure

def structure.gain.Gains.settled
  (self : structure.gain.Gains) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (site : graph.Instance) («name» : graph.Name)
  (through : Option graph.Instance) :
  Result (Bool × structure.gain.Gains)
  := do
  let o ← structure.gain.Gains.stopped self
  let b := core.option.Option.is_some o
  if b
  then ok (false, self)
  else
    let b1 ←
      structure.deferred.Facts.fixed_lookup facts scopes site «name» through
    if b1
    then ok (true, self)
    else
      let b2 ← scope.deferred.Scopes.fixed_opened scopes site through
      if b2
      then
        match through with
        | none =>
          let needs ←
            structure.gain.Facts.owners facts scopes (some site) «name»
              (alloc.vec.Vec.new structure.gain.Check)
          let s := alloc.vec.Vec.deref needs
          let (b3, e, u) ←
            structure.gain.Evidence.settle self.free arena scopes facts
              self.uses false s
          ok (b3, { self with free := e, uses := u })
        | some level =>
          let l ← scope.Scopes.level scopes level
          let needs ←
            structure.gain.Facts.owners facts scopes l.parent «name»
              (alloc.vec.Vec.new structure.gain.Check)
          let s := alloc.vec.Vec.deref needs
          let (b3, e, u) ←
            structure.gain.Evidence.settle self.behind arena scopes facts
              self.uses true s
          ok (b3, { self with behind := e, uses := u })
      else ok (false, self)

def structure.gain.Gains.enclosing_reason
  (self : structure.gain.Gains) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (owner : graph.Instance) («name» : graph.Name) :
  Result (Bool × structure.gain.Gains)
  := do
  let b ← scope.deferred.Scopes.fixed_binding scopes arena owner
  if b
  then ok (true, self)
  else
    let b1 ← scope.deferred.Scopes.fixed_opened scopes owner none
    if b1
    then
      let needs ←
        alloc.vec.Vec.push (alloc.vec.Vec.new structure.gain.Check)
          (structure.gain.Check.Bound owner «name»)
      let s := alloc.vec.Vec.deref needs
      let (b2, e, u) ←
        structure.gain.Evidence.settle self.free arena scopes facts self.uses
          false s
      ok (b2, { self with free := e, uses := u })
    else ok (false, self)

def structure.gain.Gains.marker_miss
  (self : structure.gain.Gains) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (site : graph.Instance) (receiver : graph.Node)
  (route : structure.Route) :
  Result (Bool × structure.gain.Gains)
  := do
  let b ←
    structure.deferred.Facts.retains_input facts arena scopes site receiver
      route
  if b
  then ok (true, self)
  else
    let b1 ←
      match route with
      | structure.Route.Pending => ok false
      | structure.Route.Declared _ => ok false
      | structure.Route.BranchOnly _ => ok false
      | structure.Route.Failure => ok false
      | structure.Route.Intrinsic _ _ => ok false
      | structure.Route.Extension m =>
        match m with
        | structure.Miss.May => ok false
        | structure.Miss.Always => ok true
    if b1
    then
      let (b2, needs) ←
        structure.gain.Facts.fixed_route facts arena scopes site receiver false
          (alloc.vec.Vec.new structure.gain.Check)
      if b2
      then
        let s := alloc.vec.Vec.deref needs
        let (b3, e, u) ←
          structure.gain.Evidence.settle self.free arena scopes facts
            self.uses false s
        ok (b3, { self with free := e, uses := u })
      else ok (false, self)
    else ok (false, self)

def structure.gain.Gains.opened_reason
  (self : structure.gain.Gains) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (site : graph.Instance) («name» : graph.Name)
  (level : graph.Instance) :
  Result (Bool × structure.gain.Gains)
  := do
  let b ← scope.deferred.Scopes.fixed_opened scopes site (some level)
  if b
  then
    structure.gain.Gains.settled self arena scopes facts site «name» (some
      level)
  else
    let needs ←
      structure.gain.Facts.owners facts scopes (some site) «name»
        (alloc.vec.Vec.new structure.gain.Check)
    let needs1 ←
      alloc.vec.Vec.push needs (structure.gain.Check.Supplied site «name»)
    let s := alloc.vec.Vec.deref needs1
    let (b1, e, u) ←
      structure.gain.Evidence.settle self.behind arena scopes facts self.uses
        true s
    ok (b1, { self with behind := e, uses := u })

def reports.detection.fixed_marker
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) («at» : (graph.Node × graph.Instance))
  (reason : ((Option graph.Node) × reports.detection.Ineffective))
  (gains : structure.gain.Gains) :
  Result (Bool × structure.gain.Gains)
  := do
  let (core, owner) := «at»
  let (dot, why) := reason
  let l ← scope.Scopes.level scopes owner
  if l.region = 0#usize
  then ok (true, gains)
  else
    match dot with
    | none =>
      match why with
      | reports.detection.Ineffective.Property => ok (true, gains)
      | reports.detection.Ineffective.Opened =>
        let e ← graph.Graph.expr arena core
        match e.term with
        | graph.Term.Number _ => ok (false, gains)
        | graph.Term.Text _ _ => ok (false, gains)
        | graph.Term.Boolean _ => ok (false, gains)
        | graph.Term.Empty => ok (false, gains)
        | graph.Term.Read «name» =>
          let r ← structure.Facts.reference facts core
          match r.resolution with
          | structure.Resolution.Unused => ok (false, gains)
          | structure.Resolution.Pending => ok (false, gains)
          | structure.Resolution.Present => ok (false, gains)
          | structure.Resolution.Missing => ok (false, gains)
          | structure.Resolution.Parameter _ => ok (false, gains)
          | structure.Resolution.Direct _ => ok (false, gains)
          | structure.Resolution.Opened level _ =>
            structure.gain.Gains.opened_reason gains arena scopes facts owner
              «name» level
          | structure.Resolution.Ambiguous level =>
            structure.gain.Gains.opened_reason gains arena scopes facts owner
              «name» level
        | graph.Term.Parameter _ => ok (false, gains)
        | graph.Term.Hole => ok (false, gains)
        | graph.Term.Grace _ _ _ => ok (false, gains)
        | graph.Term.Block _ => ok (false, gains)
        | graph.Term.Capture _ => ok (false, gains)
        | graph.Term.List _ => ok (false, gains)
        | graph.Term.Call _ _ => ok (false, gains)
        | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
        | graph.Term.Select _ _ => ok (false, gains)
        | graph.Term.Spread _ _ => ok (false, gains)
        | graph.Term.Unary _ _ => ok (false, gains)
        | graph.Term.Binary _ _ _ => ok (false, gains)
        | graph.Term.Comparison _ _ => ok (false, gains)
      | reports.detection.Ineffective.Builtin => ok (true, gains)
      | reports.detection.Ineffective.Branch =>
        let e ← graph.Graph.expr arena core
        match e.term with
        | graph.Term.Number _ => ok (false, gains)
        | graph.Term.Text _ _ => ok (false, gains)
        | graph.Term.Boolean _ => ok (false, gains)
        | graph.Term.Empty => ok (false, gains)
        | graph.Term.Read «name» =>
          structure.gain.Gains.settled gains arena scopes facts owner «name»
            none
        | graph.Term.Parameter _ => ok (false, gains)
        | graph.Term.Hole => ok (false, gains)
        | graph.Term.Grace _ _ _ => ok (false, gains)
        | graph.Term.Block _ => ok (false, gains)
        | graph.Term.Capture _ => ok (false, gains)
        | graph.Term.List _ => ok (false, gains)
        | graph.Term.Call _ _ => ok (false, gains)
        | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
        | graph.Term.Select _ _ => ok (false, gains)
        | graph.Term.Spread _ _ => ok (false, gains)
        | graph.Term.Unary _ _ => ok (false, gains)
        | graph.Term.Binary _ _ _ => ok (false, gains)
        | graph.Term.Comparison _ _ => ok (false, gains)
      | reports.detection.Ineffective.Explicit =>
        let supplied ←
          reports.detection.fixed_parameter arena scopes facts core
        ok (supplied, gains)
      | reports.detection.Ineffective.Enclosing =>
        let e ← graph.Graph.expr arena core
        match e.term with
        | graph.Term.Number _ => ok (false, gains)
        | graph.Term.Text _ _ => ok (false, gains)
        | graph.Term.Boolean _ => ok (false, gains)
        | graph.Term.Empty => ok (false, gains)
        | graph.Term.Read «name» =>
          let r ← structure.Facts.reference facts core
          match r.resolution with
          | structure.Resolution.Unused => ok (false, gains)
          | structure.Resolution.Pending => ok (false, gains)
          | structure.Resolution.Present => ok (false, gains)
          | structure.Resolution.Missing => ok (false, gains)
          | structure.Resolution.Parameter at1 =>
            structure.gain.Gains.enclosing_reason gains arena scopes facts at1
              «name»
          | structure.Resolution.Direct _ => ok (false, gains)
          | structure.Resolution.Opened _ _ => ok (false, gains)
          | structure.Resolution.Ambiguous _ => ok (false, gains)
        | graph.Term.Parameter _ => ok (false, gains)
        | graph.Term.Hole => ok (false, gains)
        | graph.Term.Grace _ _ _ => ok (false, gains)
        | graph.Term.Block _ => ok (false, gains)
        | graph.Term.Capture _ => ok (false, gains)
        | graph.Term.List _ => ok (false, gains)
        | graph.Term.Call _ _ => ok (false, gains)
        | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
        | graph.Term.Select _ _ => ok (false, gains)
        | graph.Term.Spread _ _ => ok (false, gains)
        | graph.Term.Unary _ _ => ok (false, gains)
        | graph.Term.Binary _ _ _ => ok (false, gains)
        | graph.Term.Comparison _ _ => ok (false, gains)
      | reports.detection.Ineffective.Closed =>
        let e ← graph.Graph.expr arena core
        match e.term with
        | graph.Term.Number _ => ok (false, gains)
        | graph.Term.Text _ _ => ok (false, gains)
        | graph.Term.Boolean _ => ok (false, gains)
        | graph.Term.Empty => ok (false, gains)
        | graph.Term.Read «name» =>
          structure.gain.Gains.settled gains arena scopes facts owner «name»
            none
        | graph.Term.Parameter _ => ok (false, gains)
        | graph.Term.Hole => ok (false, gains)
        | graph.Term.Grace _ _ _ => ok (false, gains)
        | graph.Term.Block _ => ok (false, gains)
        | graph.Term.Capture _ => ok (false, gains)
        | graph.Term.List _ => ok (false, gains)
        | graph.Term.Call _ _ => ok (false, gains)
        | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
        | graph.Term.Select _ _ => ok (false, gains)
        | graph.Term.Spread _ _ => ok (false, gains)
        | graph.Term.Unary _ _ => ok (false, gains)
        | graph.Term.Binary _ _ _ => ok (false, gains)
        | graph.Term.Comparison _ _ => ok (false, gains)
      | reports.detection.Ineffective.Head =>
        let supplied ←
          reports.detection.fixed_parameter arena scopes facts core
        ok (supplied, gains)
      | reports.detection.Ineffective.Uninferred => ok (false, gains)
      | reports.detection.Ineffective.Structural => ok (true, gains)
      | reports.detection.Ineffective.Intrinsic m =>
        match m with
        | structure.Miss.May => ok (false, gains)
        | structure.Miss.Always => ok (¬ false, gains)
    | some edge =>
      let e ← graph.Graph.expr arena edge
      match e.term with
      | graph.Term.Number _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Text _ _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Boolean _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Empty =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Read _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Parameter _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Hole =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Grace _ _ _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Block _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Capture _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.List _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Call _ _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Dot receiver _ _ _ _ =>
        let n ← structure.plain arena receiver
        let supplied ← reports.detection.fixed_parameter arena scopes facts n
        let lexical ←
          match why with
          | reports.detection.Ineffective.Property => ok false
          | reports.detection.Ineffective.Opened => ok true
          | reports.detection.Ineffective.Builtin => ok false
          | reports.detection.Ineffective.Branch => ok false
          | reports.detection.Ineffective.Explicit => ok false
          | reports.detection.Ineffective.Enclosing => ok true
          | reports.detection.Ineffective.Closed => ok false
          | reports.detection.Ineffective.Head => ok false
          | reports.detection.Ineffective.Uninferred => ok false
          | reports.detection.Ineffective.Structural => ok false
          | reports.detection.Ineffective.Intrinsic _ => ok false
        if supplied
        then
          let «open» ← reports.detection.confirmed map edge
          match why with
          | reports.detection.Ineffective.Property => ok (true, gains)
          | reports.detection.Ineffective.Opened =>
            let e1 ← graph.Graph.expr arena core
            match e1.term with
            | graph.Term.Number _ => ok (false, gains)
            | graph.Term.Text _ _ => ok (false, gains)
            | graph.Term.Boolean _ => ok (false, gains)
            | graph.Term.Empty => ok (false, gains)
            | graph.Term.Read «name» =>
              let r ← structure.Facts.reference facts core
              match r.resolution with
              | structure.Resolution.Unused => ok (false, gains)
              | structure.Resolution.Pending => ok (false, gains)
              | structure.Resolution.Present => ok (false, gains)
              | structure.Resolution.Missing => ok (false, gains)
              | structure.Resolution.Parameter _ => ok (false, gains)
              | structure.Resolution.Direct _ => ok (false, gains)
              | structure.Resolution.Opened level _ =>
                structure.gain.Gains.opened_reason gains arena scopes facts
                  owner «name» level
              | structure.Resolution.Ambiguous level =>
                structure.gain.Gains.opened_reason gains arena scopes facts
                  owner «name» level
            | graph.Term.Parameter _ => ok (false, gains)
            | graph.Term.Hole => ok (false, gains)
            | graph.Term.Grace _ _ _ => ok (false, gains)
            | graph.Term.Block _ => ok (false, gains)
            | graph.Term.Capture _ => ok (false, gains)
            | graph.Term.List _ => ok (false, gains)
            | graph.Term.Call _ _ => ok (false, gains)
            | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
            | graph.Term.Select _ _ => ok (false, gains)
            | graph.Term.Spread _ _ => ok (false, gains)
            | graph.Term.Unary _ _ => ok (false, gains)
            | graph.Term.Binary _ _ _ => ok (false, gains)
            | graph.Term.Comparison _ _ => ok (false, gains)
          | reports.detection.Ineffective.Builtin => ok (true, gains)
          | reports.detection.Ineffective.Branch =>
            let e1 ← graph.Graph.expr arena core
            match e1.term with
            | graph.Term.Number _ => ok (false, gains)
            | graph.Term.Text _ _ => ok (false, gains)
            | graph.Term.Boolean _ => ok (false, gains)
            | graph.Term.Empty => ok (false, gains)
            | graph.Term.Read «name» =>
              structure.gain.Gains.settled gains arena scopes facts owner
                «name» none
            | graph.Term.Parameter _ => ok (false, gains)
            | graph.Term.Hole => ok (false, gains)
            | graph.Term.Grace _ _ _ => ok (false, gains)
            | graph.Term.Block _ => ok (false, gains)
            | graph.Term.Capture _ => ok (false, gains)
            | graph.Term.List _ => ok (false, gains)
            | graph.Term.Call _ _ => ok (false, gains)
            | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
            | graph.Term.Select _ _ => ok (false, gains)
            | graph.Term.Spread _ _ => ok (false, gains)
            | graph.Term.Unary _ _ => ok (false, gains)
            | graph.Term.Binary _ _ _ => ok (false, gains)
            | graph.Term.Comparison _ _ => ok (false, gains)
          | reports.detection.Ineffective.Explicit =>
            let supplied1 ←
              reports.detection.fixed_parameter arena scopes facts core
            ok (supplied1, gains)
          | reports.detection.Ineffective.Enclosing =>
            let e1 ← graph.Graph.expr arena core
            match e1.term with
            | graph.Term.Number _ => ok (false, gains)
            | graph.Term.Text _ _ => ok (false, gains)
            | graph.Term.Boolean _ => ok (false, gains)
            | graph.Term.Empty => ok (false, gains)
            | graph.Term.Read «name» =>
              let r ← structure.Facts.reference facts core
              match r.resolution with
              | structure.Resolution.Unused => ok (false, gains)
              | structure.Resolution.Pending => ok (false, gains)
              | structure.Resolution.Present => ok (false, gains)
              | structure.Resolution.Missing => ok (false, gains)
              | structure.Resolution.Parameter at1 =>
                structure.gain.Gains.enclosing_reason gains arena scopes facts
                  at1 «name»
              | structure.Resolution.Direct _ => ok (false, gains)
              | structure.Resolution.Opened _ _ => ok (false, gains)
              | structure.Resolution.Ambiguous _ => ok (false, gains)
            | graph.Term.Parameter _ => ok (false, gains)
            | graph.Term.Hole => ok (false, gains)
            | graph.Term.Grace _ _ _ => ok (false, gains)
            | graph.Term.Block _ => ok (false, gains)
            | graph.Term.Capture _ => ok (false, gains)
            | graph.Term.List _ => ok (false, gains)
            | graph.Term.Call _ _ => ok (false, gains)
            | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
            | graph.Term.Select _ _ => ok (false, gains)
            | graph.Term.Spread _ _ => ok (false, gains)
            | graph.Term.Unary _ _ => ok (false, gains)
            | graph.Term.Binary _ _ _ => ok (false, gains)
            | graph.Term.Comparison _ _ => ok (false, gains)
          | reports.detection.Ineffective.Closed =>
            let e1 ← graph.Graph.expr arena core
            match e1.term with
            | graph.Term.Number _ => ok (false, gains)
            | graph.Term.Text _ _ => ok (false, gains)
            | graph.Term.Boolean _ => ok (false, gains)
            | graph.Term.Empty => ok (false, gains)
            | graph.Term.Read «name» =>
              structure.gain.Gains.settled gains arena scopes facts owner
                «name» none
            | graph.Term.Parameter _ => ok (false, gains)
            | graph.Term.Hole => ok (false, gains)
            | graph.Term.Grace _ _ _ => ok (false, gains)
            | graph.Term.Block _ => ok (false, gains)
            | graph.Term.Capture _ => ok (false, gains)
            | graph.Term.List _ => ok (false, gains)
            | graph.Term.Call _ _ => ok (false, gains)
            | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
            | graph.Term.Select _ _ => ok (false, gains)
            | graph.Term.Spread _ _ => ok (false, gains)
            | graph.Term.Unary _ _ => ok (false, gains)
            | graph.Term.Binary _ _ _ => ok (false, gains)
            | graph.Term.Comparison _ _ => ok (false, gains)
          | reports.detection.Ineffective.Head =>
            let supplied1 ←
              reports.detection.fixed_parameter arena scopes facts core
            ok (supplied1, gains)
          | reports.detection.Ineffective.Uninferred => ok (false, gains)
          | reports.detection.Ineffective.Structural => ok (true, gains)
          | reports.detection.Ineffective.Intrinsic m =>
            match m with
            | structure.Miss.May => ok (supplied, gains)
            | structure.Miss.Always => ok (¬ «open», gains)
        else
          let b ← scope.deferred.Scopes.fixed_receiver scopes owner receiver
          if b
          then
            let «open» ← reports.detection.confirmed map edge
            match why with
            | reports.detection.Ineffective.Property => ok (true, gains)
            | reports.detection.Ineffective.Opened =>
              let e1 ← graph.Graph.expr arena core
              match e1.term with
              | graph.Term.Number _ => ok (false, gains)
              | graph.Term.Text _ _ => ok (false, gains)
              | graph.Term.Boolean _ => ok (false, gains)
              | graph.Term.Empty => ok (false, gains)
              | graph.Term.Read «name» =>
                let r ← structure.Facts.reference facts core
                match r.resolution with
                | structure.Resolution.Unused => ok (false, gains)
                | structure.Resolution.Pending => ok (false, gains)
                | structure.Resolution.Present => ok (false, gains)
                | structure.Resolution.Missing => ok (false, gains)
                | structure.Resolution.Parameter _ => ok (false, gains)
                | structure.Resolution.Direct _ => ok (false, gains)
                | structure.Resolution.Opened level _ =>
                  structure.gain.Gains.opened_reason gains arena scopes facts
                    owner «name» level
                | structure.Resolution.Ambiguous level =>
                  structure.gain.Gains.opened_reason gains arena scopes facts
                    owner «name» level
              | graph.Term.Parameter _ => ok (false, gains)
              | graph.Term.Hole => ok (false, gains)
              | graph.Term.Grace _ _ _ => ok (false, gains)
              | graph.Term.Block _ => ok (false, gains)
              | graph.Term.Capture _ => ok (false, gains)
              | graph.Term.List _ => ok (false, gains)
              | graph.Term.Call _ _ => ok (false, gains)
              | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
              | graph.Term.Select _ _ => ok (false, gains)
              | graph.Term.Spread _ _ => ok (false, gains)
              | graph.Term.Unary _ _ => ok (false, gains)
              | graph.Term.Binary _ _ _ => ok (false, gains)
              | graph.Term.Comparison _ _ => ok (false, gains)
            | reports.detection.Ineffective.Builtin => ok (true, gains)
            | reports.detection.Ineffective.Branch =>
              let e1 ← graph.Graph.expr arena core
              match e1.term with
              | graph.Term.Number _ => ok (false, gains)
              | graph.Term.Text _ _ => ok (false, gains)
              | graph.Term.Boolean _ => ok (false, gains)
              | graph.Term.Empty => ok (false, gains)
              | graph.Term.Read «name» =>
                structure.gain.Gains.settled gains arena scopes facts owner
                  «name» none
              | graph.Term.Parameter _ => ok (false, gains)
              | graph.Term.Hole => ok (false, gains)
              | graph.Term.Grace _ _ _ => ok (false, gains)
              | graph.Term.Block _ => ok (false, gains)
              | graph.Term.Capture _ => ok (false, gains)
              | graph.Term.List _ => ok (false, gains)
              | graph.Term.Call _ _ => ok (false, gains)
              | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
              | graph.Term.Select _ _ => ok (false, gains)
              | graph.Term.Spread _ _ => ok (false, gains)
              | graph.Term.Unary _ _ => ok (false, gains)
              | graph.Term.Binary _ _ _ => ok (false, gains)
              | graph.Term.Comparison _ _ => ok (false, gains)
            | reports.detection.Ineffective.Explicit =>
              let supplied1 ←
                reports.detection.fixed_parameter arena scopes facts core
              ok (supplied1, gains)
            | reports.detection.Ineffective.Enclosing =>
              let e1 ← graph.Graph.expr arena core
              match e1.term with
              | graph.Term.Number _ => ok (false, gains)
              | graph.Term.Text _ _ => ok (false, gains)
              | graph.Term.Boolean _ => ok (false, gains)
              | graph.Term.Empty => ok (false, gains)
              | graph.Term.Read «name» =>
                let r ← structure.Facts.reference facts core
                match r.resolution with
                | structure.Resolution.Unused => ok (false, gains)
                | structure.Resolution.Pending => ok (false, gains)
                | structure.Resolution.Present => ok (false, gains)
                | structure.Resolution.Missing => ok (false, gains)
                | structure.Resolution.Parameter at1 =>
                  structure.gain.Gains.enclosing_reason gains arena scopes
                    facts at1 «name»
                | structure.Resolution.Direct _ => ok (false, gains)
                | structure.Resolution.Opened _ _ => ok (false, gains)
                | structure.Resolution.Ambiguous _ => ok (false, gains)
              | graph.Term.Parameter _ => ok (false, gains)
              | graph.Term.Hole => ok (false, gains)
              | graph.Term.Grace _ _ _ => ok (false, gains)
              | graph.Term.Block _ => ok (false, gains)
              | graph.Term.Capture _ => ok (false, gains)
              | graph.Term.List _ => ok (false, gains)
              | graph.Term.Call _ _ => ok (false, gains)
              | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
              | graph.Term.Select _ _ => ok (false, gains)
              | graph.Term.Spread _ _ => ok (false, gains)
              | graph.Term.Unary _ _ => ok (false, gains)
              | graph.Term.Binary _ _ _ => ok (false, gains)
              | graph.Term.Comparison _ _ => ok (false, gains)
            | reports.detection.Ineffective.Closed =>
              let e1 ← graph.Graph.expr arena core
              match e1.term with
              | graph.Term.Number _ => ok (false, gains)
              | graph.Term.Text _ _ => ok (false, gains)
              | graph.Term.Boolean _ => ok (false, gains)
              | graph.Term.Empty => ok (false, gains)
              | graph.Term.Read «name» =>
                structure.gain.Gains.settled gains arena scopes facts owner
                  «name» none
              | graph.Term.Parameter _ => ok (false, gains)
              | graph.Term.Hole => ok (false, gains)
              | graph.Term.Grace _ _ _ => ok (false, gains)
              | graph.Term.Block _ => ok (false, gains)
              | graph.Term.Capture _ => ok (false, gains)
              | graph.Term.List _ => ok (false, gains)
              | graph.Term.Call _ _ => ok (false, gains)
              | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
              | graph.Term.Select _ _ => ok (false, gains)
              | graph.Term.Spread _ _ => ok (false, gains)
              | graph.Term.Unary _ _ => ok (false, gains)
              | graph.Term.Binary _ _ _ => ok (false, gains)
              | graph.Term.Comparison _ _ => ok (false, gains)
            | reports.detection.Ineffective.Head =>
              let supplied1 ←
                reports.detection.fixed_parameter arena scopes facts core
              ok (supplied1, gains)
            | reports.detection.Ineffective.Uninferred => ok (false, gains)
            | reports.detection.Ineffective.Structural => ok (true, gains)
            | reports.detection.Ineffective.Intrinsic m =>
              match m with
              | structure.Miss.May => ok (supplied, gains)
              | structure.Miss.Always => ok (¬ «open», gains)
          else
            if lexical
            then
              let r ← structure.Facts.reference facts edge
              let (b1, gains1) ←
                structure.gain.Gains.marker_miss gains arena scopes facts owner
                  receiver r.route
              if b1
              then
                let «open» ← reports.detection.confirmed map edge
                match why with
                | reports.detection.Ineffective.Property => ok (true, gains1)
                | reports.detection.Ineffective.Opened =>
                  let e1 ← graph.Graph.expr arena core
                  match e1.term with
                  | graph.Term.Number _ => ok (false, gains1)
                  | graph.Term.Text _ _ => ok (false, gains1)
                  | graph.Term.Boolean _ => ok (false, gains1)
                  | graph.Term.Empty => ok (false, gains1)
                  | graph.Term.Read «name» =>
                    let r1 ← structure.Facts.reference facts core
                    match r1.resolution with
                    | structure.Resolution.Unused => ok (false, gains1)
                    | structure.Resolution.Pending => ok (false, gains1)
                    | structure.Resolution.Present => ok (false, gains1)
                    | structure.Resolution.Missing => ok (false, gains1)
                    | structure.Resolution.Parameter _ => ok (false, gains1)
                    | structure.Resolution.Direct _ => ok (false, gains1)
                    | structure.Resolution.Opened level _ =>
                      structure.gain.Gains.opened_reason gains1 arena scopes
                        facts owner «name» level
                    | structure.Resolution.Ambiguous level =>
                      structure.gain.Gains.opened_reason gains1 arena scopes
                        facts owner «name» level
                  | graph.Term.Parameter _ => ok (false, gains1)
                  | graph.Term.Hole => ok (false, gains1)
                  | graph.Term.Grace _ _ _ => ok (false, gains1)
                  | graph.Term.Block _ => ok (false, gains1)
                  | graph.Term.Capture _ => ok (false, gains1)
                  | graph.Term.List _ => ok (false, gains1)
                  | graph.Term.Call _ _ => ok (false, gains1)
                  | graph.Term.Dot _ _ _ _ _ => ok (false, gains1)
                  | graph.Term.Select _ _ => ok (false, gains1)
                  | graph.Term.Spread _ _ => ok (false, gains1)
                  | graph.Term.Unary _ _ => ok (false, gains1)
                  | graph.Term.Binary _ _ _ => ok (false, gains1)
                  | graph.Term.Comparison _ _ => ok (false, gains1)
                | reports.detection.Ineffective.Builtin => ok (true, gains1)
                | reports.detection.Ineffective.Branch =>
                  let e1 ← graph.Graph.expr arena core
                  match e1.term with
                  | graph.Term.Number _ => ok (false, gains1)
                  | graph.Term.Text _ _ => ok (false, gains1)
                  | graph.Term.Boolean _ => ok (false, gains1)
                  | graph.Term.Empty => ok (false, gains1)
                  | graph.Term.Read «name» =>
                    structure.gain.Gains.settled gains1 arena scopes facts
                      owner «name» none
                  | graph.Term.Parameter _ => ok (false, gains1)
                  | graph.Term.Hole => ok (false, gains1)
                  | graph.Term.Grace _ _ _ => ok (false, gains1)
                  | graph.Term.Block _ => ok (false, gains1)
                  | graph.Term.Capture _ => ok (false, gains1)
                  | graph.Term.List _ => ok (false, gains1)
                  | graph.Term.Call _ _ => ok (false, gains1)
                  | graph.Term.Dot _ _ _ _ _ => ok (false, gains1)
                  | graph.Term.Select _ _ => ok (false, gains1)
                  | graph.Term.Spread _ _ => ok (false, gains1)
                  | graph.Term.Unary _ _ => ok (false, gains1)
                  | graph.Term.Binary _ _ _ => ok (false, gains1)
                  | graph.Term.Comparison _ _ => ok (false, gains1)
                | reports.detection.Ineffective.Explicit =>
                  let supplied1 ←
                    reports.detection.fixed_parameter arena scopes facts core
                  ok (supplied1, gains1)
                | reports.detection.Ineffective.Enclosing =>
                  let e1 ← graph.Graph.expr arena core
                  match e1.term with
                  | graph.Term.Number _ => ok (false, gains1)
                  | graph.Term.Text _ _ => ok (false, gains1)
                  | graph.Term.Boolean _ => ok (false, gains1)
                  | graph.Term.Empty => ok (false, gains1)
                  | graph.Term.Read «name» =>
                    let r1 ← structure.Facts.reference facts core
                    match r1.resolution with
                    | structure.Resolution.Unused => ok (false, gains1)
                    | structure.Resolution.Pending => ok (false, gains1)
                    | structure.Resolution.Present => ok (false, gains1)
                    | structure.Resolution.Missing => ok (false, gains1)
                    | structure.Resolution.Parameter at1 =>
                      structure.gain.Gains.enclosing_reason gains1 arena scopes
                        facts at1 «name»
                    | structure.Resolution.Direct _ => ok (false, gains1)
                    | structure.Resolution.Opened _ _ => ok (false, gains1)
                    | structure.Resolution.Ambiguous _ => ok (false, gains1)
                  | graph.Term.Parameter _ => ok (false, gains1)
                  | graph.Term.Hole => ok (false, gains1)
                  | graph.Term.Grace _ _ _ => ok (false, gains1)
                  | graph.Term.Block _ => ok (false, gains1)
                  | graph.Term.Capture _ => ok (false, gains1)
                  | graph.Term.List _ => ok (false, gains1)
                  | graph.Term.Call _ _ => ok (false, gains1)
                  | graph.Term.Dot _ _ _ _ _ => ok (false, gains1)
                  | graph.Term.Select _ _ => ok (false, gains1)
                  | graph.Term.Spread _ _ => ok (false, gains1)
                  | graph.Term.Unary _ _ => ok (false, gains1)
                  | graph.Term.Binary _ _ _ => ok (false, gains1)
                  | graph.Term.Comparison _ _ => ok (false, gains1)
                | reports.detection.Ineffective.Closed =>
                  let e1 ← graph.Graph.expr arena core
                  match e1.term with
                  | graph.Term.Number _ => ok (false, gains1)
                  | graph.Term.Text _ _ => ok (false, gains1)
                  | graph.Term.Boolean _ => ok (false, gains1)
                  | graph.Term.Empty => ok (false, gains1)
                  | graph.Term.Read «name» =>
                    structure.gain.Gains.settled gains1 arena scopes facts
                      owner «name» none
                  | graph.Term.Parameter _ => ok (false, gains1)
                  | graph.Term.Hole => ok (false, gains1)
                  | graph.Term.Grace _ _ _ => ok (false, gains1)
                  | graph.Term.Block _ => ok (false, gains1)
                  | graph.Term.Capture _ => ok (false, gains1)
                  | graph.Term.List _ => ok (false, gains1)
                  | graph.Term.Call _ _ => ok (false, gains1)
                  | graph.Term.Dot _ _ _ _ _ => ok (false, gains1)
                  | graph.Term.Select _ _ => ok (false, gains1)
                  | graph.Term.Spread _ _ => ok (false, gains1)
                  | graph.Term.Unary _ _ => ok (false, gains1)
                  | graph.Term.Binary _ _ _ => ok (false, gains1)
                  | graph.Term.Comparison _ _ => ok (false, gains1)
                | reports.detection.Ineffective.Head =>
                  let supplied1 ←
                    reports.detection.fixed_parameter arena scopes facts core
                  ok (supplied1, gains1)
                | reports.detection.Ineffective.Uninferred =>
                  ok (false, gains1)
                | reports.detection.Ineffective.Structural => ok (true, gains1)
                | reports.detection.Ineffective.Intrinsic m =>
                  match m with
                  | structure.Miss.May => ok (supplied, gains1)
                  | structure.Miss.Always => ok (¬ «open», gains1)
              else ok (false, gains1)
            else ok (false, gains)
      | graph.Term.Select _ _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Spread _ _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Unary _ _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Binary _ _ _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)
      | graph.Term.Comparison _ _ =>
        match why with
        | reports.detection.Ineffective.Property => ok (true, gains)
        | reports.detection.Ineffective.Opened =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter _ => ok (false, gains)
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened level _ =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
            | structure.Resolution.Ambiguous level =>
              structure.gain.Gains.opened_reason gains arena scopes facts owner
                «name» level
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Builtin => ok (true, gains)
        | reports.detection.Ineffective.Branch =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Explicit =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Enclosing =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            let r ← structure.Facts.reference facts core
            match r.resolution with
            | structure.Resolution.Unused => ok (false, gains)
            | structure.Resolution.Pending => ok (false, gains)
            | structure.Resolution.Present => ok (false, gains)
            | structure.Resolution.Missing => ok (false, gains)
            | structure.Resolution.Parameter at1 =>
              structure.gain.Gains.enclosing_reason gains arena scopes facts
                at1 «name»
            | structure.Resolution.Direct _ => ok (false, gains)
            | structure.Resolution.Opened _ _ => ok (false, gains)
            | structure.Resolution.Ambiguous _ => ok (false, gains)
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Closed =>
          let e1 ← graph.Graph.expr arena core
          match e1.term with
          | graph.Term.Number _ => ok (false, gains)
          | graph.Term.Text _ _ => ok (false, gains)
          | graph.Term.Boolean _ => ok (false, gains)
          | graph.Term.Empty => ok (false, gains)
          | graph.Term.Read «name» =>
            structure.gain.Gains.settled gains arena scopes facts owner
              «name» none
          | graph.Term.Parameter _ => ok (false, gains)
          | graph.Term.Hole => ok (false, gains)
          | graph.Term.Grace _ _ _ => ok (false, gains)
          | graph.Term.Block _ => ok (false, gains)
          | graph.Term.Capture _ => ok (false, gains)
          | graph.Term.List _ => ok (false, gains)
          | graph.Term.Call _ _ => ok (false, gains)
          | graph.Term.Dot _ _ _ _ _ => ok (false, gains)
          | graph.Term.Select _ _ => ok (false, gains)
          | graph.Term.Spread _ _ => ok (false, gains)
          | graph.Term.Unary _ _ => ok (false, gains)
          | graph.Term.Binary _ _ _ => ok (false, gains)
          | graph.Term.Comparison _ _ => ok (false, gains)
        | reports.detection.Ineffective.Head =>
          let supplied ←
            reports.detection.fixed_parameter arena scopes facts core
          ok (supplied, gains)
        | reports.detection.Ineffective.Uninferred => ok (false, gains)
        | reports.detection.Ineffective.Structural => ok (true, gains)
        | reports.detection.Ineffective.Intrinsic m =>
          match m with
          | structure.Miss.May => ok (false, gains)
          | structure.Miss.Always => ok (¬ false, gains)

def reports.detection.grace
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (n : graph.Node) (state : reports.detection.State)
  (notices : reports.Reports) :
  Result (reports.detection.State × reports.Reports)
  := do
  let o ← scope.Scopes.site scopes n
  match o with
  | none => ok (state, notices)
  | some site =>
    let e ← graph.Graph.expr arena n
    match e.term with
    | graph.Term.Number _ => ok (state, notices)
    | graph.Term.Text _ _ => ok (state, notices)
    | graph.Term.Boolean _ => ok (state, notices)
    | graph.Term.Empty => ok (state, notices)
    | graph.Term.Read _ => ok (state, notices)
    | graph.Term.Parameter _ => ok (state, notices)
    | graph.Term.Hole => ok (state, notices)
    | graph.Term.Grace _ _ _ =>
      let core ← structure.plain arena n
      let dot ← reports.detection.edge arena scopes facts core
      let e1 ← graph.Graph.expr arena core
      match e1.term with
      | graph.Term.Number _ => ok (state, notices)
      | graph.Term.Text _ _ => ok (state, notices)
      | graph.Term.Boolean _ => ok (state, notices)
      | graph.Term.Empty => ok (state, notices)
      | graph.Term.Read «name» =>
        let o1 ←
          reports.detection.ineffective arena facts map (core, «name»)
            site.owner dot
        match o1 with
        | none => ok (state, notices)
        | some why =>
          if state.decided
          then
            let (b, g) ←
              reports.detection.fixed_marker arena scopes facts map (core,
                site.owner) (dot, why) state.gains
            if b
            then
              let notices1 ←
                reports.detection.Reports.detect notices arena n
                  (reports.detection.Issue.Grace «name» why)
              ok ({ state with gains := g }, notices1)
            else ok ({ state with gains := g }, notices)
          else
            let l ← scope.Scopes.level scopes site.owner
            if l.region != 0#usize
            then
              let (b, g) ←
                reports.detection.fixed_marker arena scopes facts map (core,
                  site.owner) (dot, why) state.gains
              if b
              then
                let notices1 ←
                  reports.detection.Reports.detect notices arena n
                    (reports.detection.Issue.Grace «name» why)
                ok ({ state with gains := g }, notices1)
              else ok ({ state with gains := g }, notices)
            else
              let (why1, b) ←
                match why with
                | reports.detection.Ineffective.Property =>
                  ok (reports.detection.Ineffective.Property, false)
                | reports.detection.Ineffective.Opened =>
                  ok (reports.detection.Ineffective.Opened, false)
                | reports.detection.Ineffective.Builtin =>
                  ok (reports.detection.Ineffective.Builtin, false)
                | reports.detection.Ineffective.Branch =>
                  ok (reports.detection.Ineffective.Branch, false)
                | reports.detection.Ineffective.Explicit =>
                  ok (reports.detection.Ineffective.Explicit, false)
                | reports.detection.Ineffective.Enclosing =>
                  ok (reports.detection.Ineffective.Enclosing, false)
                | reports.detection.Ineffective.Closed =>
                  ok (reports.detection.Ineffective.Closed, false)
                | reports.detection.Ineffective.Head =>
                  ok (reports.detection.Ineffective.Head, false)
                | reports.detection.Ineffective.Uninferred =>
                  ok (reports.detection.Ineffective.Uninferred, false)
                | reports.detection.Ineffective.Structural =>
                  ok (reports.detection.Ineffective.Structural, false)
                | reports.detection.Ineffective.Intrinsic m =>
                  do
                  let b1 ←
                    match m with
                    | structure.Miss.May => ok true
                    | structure.Miss.Always => ok false
                  ok (why, b1)
              if b
              then ok (state, notices)
              else
                let (b1, g) ←
                  reports.detection.fixed_marker arena scopes facts map (core,
                    site.owner) (dot, why1) state.gains
                if b1
                then
                  let notices1 ←
                    reports.detection.Reports.detect notices arena n
                      (reports.detection.Issue.Grace «name» why1)
                  ok ({ state with gains := g }, notices1)
                else ok ({ state with gains := g }, notices)
      | graph.Term.Parameter _ => ok (state, notices)
      | graph.Term.Hole => ok (state, notices)
      | graph.Term.Grace _ _ _ => ok (state, notices)
      | graph.Term.Block _ => ok (state, notices)
      | graph.Term.Capture _ => ok (state, notices)
      | graph.Term.List _ => ok (state, notices)
      | graph.Term.Call _ _ => ok (state, notices)
      | graph.Term.Dot _ _ _ _ _ => ok (state, notices)
      | graph.Term.Select _ _ => ok (state, notices)
      | graph.Term.Spread _ _ => ok (state, notices)
      | graph.Term.Unary _ _ => ok (state, notices)
      | graph.Term.Binary _ _ _ => ok (state, notices)
      | graph.Term.Comparison _ _ => ok (state, notices)
    | graph.Term.Block _ => ok (state, notices)
    | graph.Term.Capture _ => ok (state, notices)
    | graph.Term.List _ => ok (state, notices)
    | graph.Term.Call _ _ => ok (state, notices)
    | graph.Term.Dot _ _ _ _ _ => ok (state, notices)
    | graph.Term.Select _ _ => ok (state, notices)
    | graph.Term.Spread _ _ => ok (state, notices)
    | graph.Term.Unary _ _ => ok (state, notices)
    | graph.Term.Binary _ _ _ => ok (state, notices)
    | graph.Term.Comparison _ _ => ok (state, notices)

def reports.detection.read
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (n : graph.Node) (notices : reports.Reports)
  (gains : structure.gain.Gains) :
  Result (reports.Reports × structure.gain.Gains)
  := do
  let e ← graph.Graph.expr arena n
  match e.term with
  | graph.Term.Number _ => ok (notices, gains)
  | graph.Term.Text _ _ => ok (notices, gains)
  | graph.Term.Boolean _ => ok (notices, gains)
  | graph.Term.Empty => ok (notices, gains)
  | graph.Term.Read «name» =>
    let o ← scope.Scopes.site scopes n
    match o with
    | none => ok (notices, gains)
    | some site =>
      let dot ← reports.detection.edge arena scopes facts n
      let b ← reports.detection.participates map facts dot
      if b
      then
        let r ← structure.Facts.reference facts n
        match r.resolution with
        | structure.Resolution.Unused => ok (notices, gains)
        | structure.Resolution.Pending => ok (notices, gains)
        | structure.Resolution.Present => ok (notices, gains)
        | structure.Resolution.Missing => ok (notices, gains)
        | structure.Resolution.Parameter _ => ok (notices, gains)
        | structure.Resolution.Direct m =>
          let i := facts.prelude.directive
          if m = i
          then
            let b1 ←
              match site.position with
              | walk.Position.Open => ok false
              | walk.Position.Output _ => ok false
              | walk.Position.Assignment => ok false
              | walk.Position.Grace => ok false
              | walk.Position.Callee => ok true
              | walk.Position.Argument _ => ok false
              | walk.Position.Receiver => ok false
              | walk.Position.Fallback => ok false
              | walk.Position.Selected => ok false
              | walk.Position.Selector => ok false
              | walk.Position.Item => ok false
              | walk.Position.Operand => ok false
              | walk.Position.Expanded => ok false
            if b1
            then ok (notices, gains)
            else
              let b2 ←
                structure.deferred.Facts.fixed_miss facts arena scopes
                  site.owner dot
              if b2
              then
                let notices1 ←
                  reports.detection.Reports.detect notices arena n
                    reports.detection.Issue.UnboundLoad
                ok (notices1, gains)
              else ok (notices, gains)
          else ok (notices, gains)
        | structure.Resolution.Opened _ _ => ok (notices, gains)
        | structure.Resolution.Ambiguous level =>
          let (b1, gains1) ←
            structure.gain.Gains.settled gains arena scopes facts site.owner
              «name» (some level)
          if b1
          then
            let b2 ←
              structure.deferred.Facts.fixed_miss facts arena scopes
                site.owner dot
            if b2
            then
              let notices1 ←
                reports.detection.Reports.detect notices arena n
                  (reports.detection.Issue.Ambiguous «name» level)
              ok (notices1, gains1)
            else ok (notices, gains1)
          else ok (notices, gains1)
      else ok (notices, gains)
  | graph.Term.Parameter _ => ok (notices, gains)
  | graph.Term.Hole => ok (notices, gains)
  | graph.Term.Grace _ _ _ => ok (notices, gains)
  | graph.Term.Block _ => ok (notices, gains)
  | graph.Term.Capture _ => ok (notices, gains)
  | graph.Term.List _ => ok (notices, gains)
  | graph.Term.Call _ _ => ok (notices, gains)
  | graph.Term.Dot _ _ _ _ _ => ok (notices, gains)
  | graph.Term.Select _ _ => ok (notices, gains)
  | graph.Term.Spread _ _ => ok (notices, gains)
  | graph.Term.Unary _ _ => ok (notices, gains)
  | graph.Term.Binary _ _ _ => ok (notices, gains)
  | graph.Term.Comparison _ _ => ok (notices, gains)

def structure.gain.Gains.certain_miss
  (self : structure.gain.Gains) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (site : graph.Instance) (edge : Option graph.Node)
  :
  Result (Bool × structure.gain.Gains)
  := do
  match edge with
  | none => ok (true, self)
  | some n =>
    let l ← scope.Scopes.level scopes site
    if l.region = 0#usize
    then ok (true, self)
    else
      let r ← structure.Facts.reference facts n
      let e ← graph.Graph.expr arena n
      match e.term with
      | graph.Term.Number _ => ok (false, self)
      | graph.Term.Text _ _ => ok (false, self)
      | graph.Term.Boolean _ => ok (false, self)
      | graph.Term.Empty => ok (false, self)
      | graph.Term.Read _ => ok (false, self)
      | graph.Term.Parameter _ => ok (false, self)
      | graph.Term.Hole => ok (false, self)
      | graph.Term.Grace _ _ _ => ok (false, self)
      | graph.Term.Block _ => ok (false, self)
      | graph.Term.Capture _ => ok (false, self)
      | graph.Term.List _ => ok (false, self)
      | graph.Term.Call _ _ => ok (false, self)
      | graph.Term.Dot receiver _ _ _ _ =>
        let (route, b) ←
          match r.route with
          | structure.Route.Pending => ok (structure.Route.Pending, false)
          | structure.Route.Declared _ => ok (r.route, false)
          | structure.Route.BranchOnly _ => ok (r.route, false)
          | structure.Route.Failure => ok (structure.Route.Failure, false)
          | structure.Route.Intrinsic _ _ => ok (r.route, false)
          | structure.Route.Extension m =>
            do
            let b1 ←
              match m with
              | structure.Miss.May => ok false
              | structure.Miss.Always => ok true
            ok (r.route, b1)
        if b
        then
          let head ← structure.queries.path_head arena receiver
          let e1 ← graph.Graph.expr arena head
          let b1 ←
            match e1.term with
            | graph.Term.Number _ => ok false
            | graph.Term.Text _ _ => ok false
            | graph.Term.Boolean _ => ok false
            | graph.Term.Empty => ok false
            | graph.Term.Read _ => ok true
            | graph.Term.Parameter _ => ok true
            | graph.Term.Hole => ok false
            | graph.Term.Grace _ _ _ => ok false
            | graph.Term.Block _ => ok true
            | graph.Term.Capture _ => ok false
            | graph.Term.List _ => ok false
            | graph.Term.Call _ _ => ok false
            | graph.Term.Dot _ _ _ _ _ => ok false
            | graph.Term.Select _ _ => ok false
            | graph.Term.Spread _ _ => ok false
            | graph.Term.Unary _ _ => ok false
            | graph.Term.Binary _ _ _ => ok false
            | graph.Term.Comparison _ _ => ok false
          if b1
          then
            let b2 ← scope.deferred.Scopes.independent scopes site
            if b2
            then ok (true, self)
            else
              structure.gain.Gains.marker_miss self arena scopes facts site
                receiver route
          else
            let p ← graph.Graph.property arena facts.prelude.directive
            let o ← modules.directive arena p.name head
            let b2 := core.option.Option.is_none o
            ok (b2, self)
        else ok (false, self)
      | graph.Term.Select _ _ => ok (false, self)
      | graph.Term.Spread _ _ => ok (false, self)
      | graph.Term.Unary _ _ => ok (false, self)
      | graph.Term.Binary _ _ _ => ok (false, self)
      | graph.Term.Comparison _ _ => ok (false, self)

@[rust_loop]
def reports.detection.closed_loop
  (iter : core.slice.iter.Iter graph.Node) (arena : graph.Graph)
  (scopes : scope.Scopes) (facts : structure.Facts) (map : overlay.Map)
  (id : graph.Instance) (notices : reports.Reports)
  (gains : structure.gain.Gains) (missing : scope.Index Unit) :
  Result (reports.Reports × structure.gain.Gains)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (notices, gains)
  | some n =>
    let e ← graph.Graph.expr arena n
    match e.term with
    | graph.Term.Number _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Text _ _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Boolean _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Empty =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Read «name» =>
      let o1 ← scope.Scopes.site scopes n
      match o1 with
      | none =>
        reports.detection.closed_loop iter1 arena scopes facts map id notices
          gains missing
      | some «at» =>
        if «at».in_open
        then
          reports.detection.closed_loop iter1 arena scopes facts map id notices
            gains missing
        else
          let r ← structure.Facts.reference facts n
          let b ←
            match r.resolution with
            | structure.Resolution.Unused => ok false
            | structure.Resolution.Pending => ok false
            | structure.Resolution.Present => ok false
            | structure.Resolution.Missing => ok true
            | structure.Resolution.Parameter _ => ok false
            | structure.Resolution.Direct _ => ok false
            | structure.Resolution.Opened _ _ => ok false
            | structure.Resolution.Ambiguous _ => ok false
          if b
          then
            let fallback ← structure.fallback arena scopes n
            let o2 ← scope.Index.get missing «name» 0#usize
            let b1 := core.option.Option.is_none o2
            if b1
            then
              let b2 ← reports.detection.participates map facts fallback
              if b2
              then
                let (b3, gains1) ←
                  structure.gain.Gains.certain_miss gains arena scopes facts id
                    fallback
                if b3
                then
                  let (b4, gains2) ←
                    structure.gain.Gains.settled gains1 arena scopes facts id
                      «name» none
                  if b4
                  then
                    let (_, missing1) ←
                      scope.Index.insert missing «name» 0#usize ()
                    let notices1 ←
                      reports.detection.Reports.detect notices arena n
                        (reports.detection.Issue.Undeclared id «name»
                        fallback)
                    reports.detection.closed_loop iter1 arena scopes facts map
                      id notices1 gains2 missing1
                  else
                    reports.detection.closed_loop iter1 arena scopes facts map
                      id notices gains2 missing
                else
                  reports.detection.closed_loop iter1 arena scopes facts map id
                    notices gains1 missing
              else
                reports.detection.closed_loop iter1 arena scopes facts map id
                  notices gains missing
            else
              reports.detection.closed_loop iter1 arena scopes facts map id
                notices gains missing
          else
            reports.detection.closed_loop iter1 arena scopes facts map id
              notices gains missing
    | graph.Term.Parameter _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Hole =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Grace _ _ _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Block _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Capture _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.List _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Call _ _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Dot _ _ _ _ _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Select _ _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Spread _ _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Unary _ _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Binary _ _ _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
    | graph.Term.Comparison _ _ =>
      reports.detection.closed_loop iter1 arena scopes facts map id notices
        gains missing
partial_fixpoint

def reports.detection.closed
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (id : graph.Instance) (notices : reports.Reports)
  (gains : structure.gain.Gains) :
  Result (reports.Reports × structure.gain.Gains)
  := do
  let missing ← scope.Index.new Unit
  let s ← structure.Facts.summary facts id
  let s1 := alloc.vec.Vec.deref s.detected
  let iter ← core.slice.Slice.iter s1
  reports.detection.closed_loop iter arena scopes facts map id notices gains
    missing

@[rust_loop]
def reports.detection.State.nodes_loop
  (self : reports.detection.State) (assignments : Bool)
  (rows : alloc.vec.Vec scope.Row) (i : Std.Usize) :
  Result reports.detection.State
  := do
  if i > 0#usize
  then
    let i1 ← lift (core.num.Usize.saturating_sub i 1#usize)
    let s := alloc.vec.Vec.deref rows
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope.Row) s
        i1
    match o with
    | none => reports.detection.State.nodes_loop self assignments rows i1
    | some row =>
      let b ←
        match row.position with
        | walk.Position.Open => ok false
        | walk.Position.Output _ => ok false
        | walk.Position.Assignment => ok true
        | walk.Position.Grace => ok false
        | walk.Position.Callee => ok false
        | walk.Position.Argument _ => ok false
        | walk.Position.Receiver => ok false
        | walk.Position.Fallback => ok false
        | walk.Position.Selected => ok false
        | walk.Position.Selector => ok false
        | walk.Position.Item => ok false
        | walk.Position.Operand => ok false
        | walk.Position.Expanded => ok false
      if b = assignments
      then
        let p ←
          walk.Pending.push self.work (reports.detection.Step.Visit row.value)
        reports.detection.State.nodes_loop { self with work := p } assignments
          rows i1
      else reports.detection.State.nodes_loop self assignments rows i1
  else ok self
partial_fixpoint

def reports.detection.State.nodes
  (self : reports.detection.State) (scopes : scope.Scopes)
  (id : graph.Instance) (assignments : Bool) :
  Result reports.detection.State
  := do
  let l ← scope.Scopes.level scopes id
  let i := alloc.vec.Vec.len l.written
  reports.detection.State.nodes_loop self assignments l.written i

@[rust_loop]
def reports.detection.State.enter_loop
  (self : reports.detection.State) (list : Slice scope.Inner) (i : Std.Usize) :
  Result reports.detection.State
  := do
  if i > 0#usize
  then
    let i1 ← lift (core.num.Usize.saturating_sub i 1#usize)
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope.Inner)
        list i1
    match o with
    | none => reports.detection.State.enter_loop self list i1
    | some next =>
      let p ← walk.Pending.push self.work (reports.detection.Step.Enter next)
      reports.detection.State.enter_loop { self with work := p } list i1
  else ok self
partial_fixpoint

def reports.detection.State.enter
  (self : reports.detection.State) (list : Slice scope.Inner) :
  Result reports.detection.State
  := do
  let i := Slice.len list
  reports.detection.State.enter_loop self list i

def reports.detection.State.expression
  (self : reports.detection.State) (arena : graph.Graph)
  (scopes : scope.Scopes) (facts : structure.Facts) (map : overlay.Map)
  (n : graph.Node) (notices : reports.Reports) :
  Result (reports.detection.State × reports.Reports)
  := do
  let e ← graph.Graph.expr arena n
  match e.term with
  | graph.Term.Number _ => ok (self, notices)
  | graph.Term.Text _ _ => ok (self, notices)
  | graph.Term.Boolean _ => ok (self, notices)
  | graph.Term.Empty => ok (self, notices)
  | graph.Term.Read _ =>
    let (notices1, g) ←
      reports.detection.read arena scopes facts map n notices self.gains
    ok ({ self with gains := g }, notices1)
  | graph.Term.Parameter _ => ok (self, notices)
  | graph.Term.Hole => ok (self, notices)
  | graph.Term.Grace inner _ _ =>
    let o ← reports.detection.edge arena scopes facts n
    let b := core.option.Option.is_none o
    let (self1, notices1) ←
      if b
      then reports.detection.grace arena scopes facts map n self notices
      else ok (self, notices)
    let p ← walk.Pending.push self1.work (reports.detection.Step.Visit inner)
    ok ({ self1 with work := p }, notices1)
  | graph.Term.Block body =>
    let p ←
      walk.Pending.push self.work (reports.detection.Step.Enter
        { body, site := e.site })
    ok ({ self with work := p }, notices)
  | graph.Term.Capture _ =>
    let p ←
      walk.Pending.push self.work (reports.detection.Step.Children n 0#usize)
    ok ({ self with work := p }, notices)
  | graph.Term.List _ =>
    let p ←
      walk.Pending.push self.work (reports.detection.Step.Children n 0#usize)
    ok ({ self with work := p }, notices)
  | graph.Term.Call f args =>
    let p ← walk.Pending.push self.work (reports.detection.Step.Visit f)
    let p1 ←
      walk.Pending.push p (reports.detection.Step.Arguments args 0#usize)
    ok ({ self with work := p1 }, notices)
  | graph.Term.Dot receiver _ _ arguments fallback =>
    let p ←
      walk.Pending.push self.work (reports.detection.Step.Visit fallback)
    let r ← structure.Facts.reference facts n
    let call := core.option.Option.is_some r.lowered
    let p1 ←
      if call
      then ok p
      else
        do
        let p2 ← walk.Pending.push p (reports.detection.Step.Visit receiver)
        walk.Pending.push p2 (reports.detection.Step.MemberGrace fallback)
    let p2 ←
      match arguments with
      | none => ok p1
      | some args =>
        walk.Pending.push p1 (reports.detection.Step.Arguments args 0#usize)
    if call
    then
      let p3 ← walk.Pending.push p2 (reports.detection.Step.Visit receiver)
      ok ({ self with work := p3 }, notices)
    else ok ({ self with work := p2 }, notices)
  | graph.Term.Select _ _ =>
    let p ←
      walk.Pending.push self.work (reports.detection.Step.Children n 0#usize)
    ok ({ self with work := p }, notices)
  | graph.Term.Spread _ _ =>
    let p ←
      walk.Pending.push self.work (reports.detection.Step.Children n 0#usize)
    ok ({ self with work := p }, notices)
  | graph.Term.Unary _ _ =>
    let p ←
      walk.Pending.push self.work (reports.detection.Step.Children n 0#usize)
    ok ({ self with work := p }, notices)
  | graph.Term.Binary _ _ _ =>
    let p ←
      walk.Pending.push self.work (reports.detection.Step.Children n 0#usize)
    ok ({ self with work := p }, notices)
  | graph.Term.Comparison _ _ =>
    let p ←
      walk.Pending.push self.work (reports.detection.Step.Children n 0#usize)
    ok ({ self with work := p }, notices)

def reports.detection.State.step
  (self : reports.detection.State) (arena : graph.Graph)
  (scopes : scope.Scopes) (facts : structure.Facts) (map : overlay.Map)
  (v : reports.detection.Step) (notices : reports.Reports) :
  Result (reports.detection.State × reports.Reports)
  := do
  match v with
  | reports.detection.Step.Enter «at» =>
    let b ← scope.Scopes.before scopes «at».body
    if b
    then ok (self, notices)
    else
      let b1 ← scope.deferred.Scopes.examined scopes «at».body
      if b1
      then ok (self, notices)
      else
        let b2 ← reports.detection.reports_block arena scopes «at».body
        if b2
        then
          let i := «at».body
          let (b3, i1) ← scope.Index.insert self.seen 0#usize i ()
          if b3
          then
            let notices1 ←
              reports.Reports.import notices reports.Phase.Detection arena
                «at»
            let p ←
              walk.Pending.push self.work (reports.detection.Step.Check
                «at».body)
            let v1 ← scope.Scopes.opened scopes arena «at».body
            let s := alloc.vec.Vec.deref v1
            let self1 ←
              reports.detection.State.enter { self with work := p, seen := i1 }
                s
            ok (self1, notices1)
          else ok ({ self with seen := i1 }, notices)
        else ok (self, notices)
  | reports.detection.Step.Check id =>
    let notices1 ←
      reports.detection.targets arena scopes facts id false notices
    let s ← structure.Facts.summary facts id
    let b ← alloc.vec.Vec.is_empty s.undecided
    let notices2 ←
      if b
      then ok notices1
      else
        do
        let l ← scope.Scopes.level scopes id
        if l.fixed_list
        then
          let site ←
            match l.ingress with
            | none => ok none
            | some i =>
              match i with
              | scope.Ingress.Prelude => ok none
              | scope.Ingress.Math => ok none
              | scope.Ingress.Root => ok none
              | scope.Ingress.Member m =>
                do
                let p ← graph.Graph.property arena m
                ok p.site
              | scope.Ingress.Arm _ _ => ok none
              | scope.Ingress.Block _ => ok none
              | scope.Ingress.Inline _ => ok none
          reports.Reports.error notices1 reports.Phase.Detection site
            (reports.Reason.Detection (reports.detection.Issue.Circular id))
        else ok notices1
    let notices3 ←
      reports.detection.targets arena scopes facts id true notices2
    let a ← graph.Graph.body arena id
    let b1 ←
      match a.kind with
      | graph.Definition.Inferred => ok false
      | graph.Definition.Written => ok true
      | graph.Definition.Branch => ok true
      | graph.Definition.Family => ok false
      | graph.Definition.Alias _ _ _ => ok false
      | graph.Definition.Native _ => ok false
    let (self1, notices4) ←
      if b1
      then
        do
        let (g, r) ←
          if self.decided
          then
            do
            let (notices5, g1) ←
              reports.detection.closed arena scopes facts map id notices3
                self.gains
            ok (g1, notices5)
          else
            do
            let l ← scope.Scopes.level scopes id
            if l.region != 0#usize
            then
              let (notices5, g1) ←
                reports.detection.closed arena scopes facts map id notices3
                  self.gains
              ok (g1, notices5)
            else
              let b2 ← reports.detection.withheld arena scopes facts map id
              if b2
              then ok (self.gains, notices3)
              else
                let (notices5, g1) ←
                  reports.detection.closed arena scopes facts map id notices3
                    self.gains
                ok (g1, notices5)
        ok ({ self with gains := g }, r)
      else ok (self, notices3)
    let self2 ← reports.detection.State.nodes self1 scopes id true
    let self3 ← reports.detection.State.nodes self2 scopes id false
    let v1 ← scope.declared arena id
    let s1 := alloc.vec.Vec.deref v1
    let self4 ← reports.detection.State.enter self3 s1
    ok (self4, notices4)
  | reports.detection.Step.Visit n =>
    let (b, i) ← scope.Index.insert self.seen 1#usize n ()
    if b
    then
      reports.detection.State.expression { self with seen := i } arena scopes
        facts map n notices
    else ok ({ self with seen := i }, notices)
  | reports.detection.Step.MemberGrace n =>
    reports.detection.grace arena scopes facts map n self notices
  | reports.detection.Step.Children n i =>
    let e ← graph.Graph.expr arena n
    let o ← walk.child arena e.term i
    match o with
    | none => ok (self, notices)
    | some p =>
      let (next, _) := p
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      let p1 ←
        walk.Pending.push self.work (reports.detection.Step.Children n i1)
      let p2 ← walk.Pending.push p1 (reports.detection.Step.Visit next)
      ok ({ self with work := p2 }, notices)
  | reports.detection.Step.Arguments rows i =>
    let s ← graph.Graph.bundle_items arena rows
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice graph.Node) s
        i
    match o with
    | none => ok (self, notices)
    | some next =>
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      let p ←
        walk.Pending.push self.work (reports.detection.Step.Arguments rows i1)
      let p1 ← walk.Pending.push p (reports.detection.Step.Visit next)
      ok ({ self with work := p1 }, notices)

def structure.gain.Uses.new
  (meter : budget.Meter) : Result structure.gain.Uses := do
  let i ← scope.Index.new Unit
  let i1 ← scope.Index.new Std.Usize
  ok
    {
      seen := i,
      by_name := i1,
      edges := (alloc.vec.Vec.new ((Option graph.Node) × (Option Std.Usize))),
      by_provider := i1,
      targets := (alloc.vec.Vec.new (graph.Node × (Option Std.Usize))),
      meter
    }

def structure.gain.Gains.new
  (meter : budget.Meter) : Result structure.gain.Gains := do
  let e ← structure.gain.Evidence.new
  let m ← budget.Meter.apart meter
  let u ← structure.gain.Uses.new m
  ok { free := e, behind := e, uses := u }

@[rust_loop]
def reports.detection.Reports.detects_loop
  (self : reports.Reports) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map)
  (state : reports.detection.State) :
  Result (reports.Reports × structure.gain.Gains)
  := do
  let o ← structure.gain.Gains.stopped state.gains
  let b := core.option.Option.is_none o
  if b
  then
    let (o1, p) ← walk.Pending.pop state.work
    match o1 with
    | none => ok (self, state.gains)
    | some step =>
      let (state1, self1) ←
        reports.detection.State.step { state with work := p } arena scopes
          facts map step self
      reports.detection.Reports.detects_loop self1 arena scopes facts map
        state1
  else ok (self, state.gains)
partial_fixpoint

def reports.detection.Reports.detects
  (self : reports.Reports) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map)
  (start : ((Option graph.Instance) × Bool)) (meter : budget.Meter) :
  Result (reports.Reports × budget.Meter)
  := do
  let (root, decided) := start
  let p ← walk.Pending.new reports.detection.Step
  let i ← scope.Index.new Unit
  let g ← structure.gain.Gains.new meter
  let p1 ←
    match root with
    | none => ok p
    | some body =>
      walk.Pending.push p (reports.detection.Step.Enter { body, site := none })
  let (self1, g1) ←
    reports.detection.Reports.detects_loop self arena scopes facts map
      { work := p1, seen := i, gains := g, decided }
  let o ← structure.gain.Gains.stopped g1
  match o with
  | none => ok (self1, meter)
  | some stop => let meter1 ← budget.Meter.stop meter stop
                 ok (self1, meter1)

end katlang_kernel.planned
