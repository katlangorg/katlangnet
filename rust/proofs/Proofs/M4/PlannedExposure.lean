import Generated.KatlangKernel

/-! The declarations of the exposure stage that one more planned change of
the Rust kernel changes, and everything in this stage that calls them. The
same translator wrote them from a changed copy of the kernel. With this
change the stage pays one unit of work for an entry before it stores the
entry. The change is still a proposal to the owner. This file goes away
when the extraction is renewed. Until then it has two differences. The
names `Flow.refuses` and `Flow.collects` stand for `Flow.refused` and
`Flow.collect`. -/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace katlang_kernel.planned

def exposure.checks.Walk.rows
  (self : exposure.checks.Walk) (arena : graph.Graph) (site : graph.Instance)
  (rows : graph.Rows) :
  Result exposure.checks.Walk
  := do
  let (b, i) ← scope.Index.insert self.bundles site rows ()
  if b
  then
    let items ← graph.Graph.bundle_items arena rows
    let i1 := Slice.len items
    let (b1, m) ← budget.Meter.spend self.paths.clock i1
    if b1
    then
      let i2 := Slice.len items
      let p ← exposure.checks.Walk.rows_loop self.work site items i2
      ok
        {
          self
            with
            work := p, bundles := i, paths := { self.paths with clock := m }
        }
    else ok { self with bundles := i, paths := { self.paths with clock := m } }
  else ok { self with bundles := i }

@[rust_loop]
def exposure.checks.Walk.contents_loop
  (p : walk.Pending exposure.checks.Task) (v : alloc.vec.Vec graph.Arm)
  (i : Std.Usize) :
  Result (walk.Pending exposure.checks.Task)
  := do
  if i > 0#usize
  then
    let i1 ← lift (core.num.Usize.saturating_sub i 1#usize)
    let s := alloc.vec.Vec.deref v
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice graph.Arm) s
        i1
    match o with
    | none => exposure.checks.Walk.contents_loop p v i1
    | some arm =>
      let p1 ← walk.Pending.push p (exposure.checks.Task.Body arm.body)
      exposure.checks.Walk.contents_loop p1 v i1
  else ok p
partial_fixpoint

def exposure.checks.Walk.contents
  (self : exposure.checks.Walk) (arena : graph.Graph) (id : graph.Instance) :
  Result exposure.checks.Walk
  := do
  let a ← graph.Graph.body arena id
  match a.kind with
  | graph.Definition.Inferred =>
    exposure.checks.Walk.rows self arena id a.output
  | graph.Definition.Written =>
    exposure.checks.Walk.rows self arena id a.output
  | graph.Definition.Branch => exposure.checks.Walk.rows self arena id a.output
  | graph.Definition.Family =>
    let i := alloc.vec.Vec.len a.arms
    let (b, m) ← budget.Meter.spend self.paths.clock i
    if b
    then
      let i1 := alloc.vec.Vec.len a.arms
      let p ← exposure.checks.Walk.contents_loop self.work a.arms i1
      ok { self with work := p, paths := { self.paths with clock := m } }
    else ok { self with paths := { self.paths with clock := m } }
  | graph.Definition.Alias target _ _ =>
    let p ←
      walk.Pending.push self.work (exposure.checks.Task.Expression id target)
    ok { self with work := p }
  | graph.Definition.Native _ =>
    exposure.checks.Walk.rows self arena id a.output

def exposure.checks.Walk.declaration
  (self : exposure.checks.Walk) (arena : graph.Graph) (owner : graph.Instance)
  (id : graph.Instance) :
  Result exposure.checks.Walk
  := do
  let body ← graph.Graph.body arena id
  let b ←
    match body.assignment with
    | none => ok false
    | some d =>
      match d with
      | graph.Deconstruction.Holder _ => ok true
      | graph.Deconstruction.Projection _ _ => ok false
      | graph.Deconstruction.Helper _ _ => ok false
  if b
  then exposure.checks.Walk.rows self arena owner body.output
  else
    let p ← walk.Pending.push self.work (exposure.checks.Task.Body id)
    ok { self with work := p }

@[rust_loop]
def exposure.checks.Walk.enter_loop0
  (self : exposure.checks.Walk) (arena : graph.Graph) (i : Std.Usize)
  (v : alloc.vec.Vec graph.Member) (j : Std.Usize) :
  Result exposure.checks.Walk
  := do
  if j > 0#usize
  then
    let j1 ← lift (core.num.Usize.saturating_sub j 1#usize)
    let s := alloc.vec.Vec.deref v
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice graph.Member)
        s j1
    match o with
    | none => exposure.checks.Walk.enter_loop0 self arena i v j1
    | some m =>
      let p ← graph.Graph.property arena m
      let self1 ← exposure.checks.Walk.declaration self arena i p.body
      exposure.checks.Walk.enter_loop0 self1 arena i v j1
  else ok self
partial_fixpoint

def exposure.checks.Walk.enter
  (self : exposure.checks.Walk) (arena : graph.Graph) (scopes : scope.Scopes)
  (id : graph.Instance) :
  Result exposure.checks.Walk
  := do
  let b ← scope.Scopes.before scopes id
  if b
  then ok self
  else
    let (b1, i) ← scope.Index.insert self.bodies id 0#usize ()
    if b1
    then
      let self1 ←
        exposure.checks.Walk.contents { self with bodies := i } arena id
      let body ← graph.Graph.body arena id
      let opens ← graph.Graph.bundle_items arena body.opens
      let i1 := alloc.vec.Vec.len body.properties
      let (b2, m) ← budget.Meter.spend self1.paths.clock i1
      if b2
      then
        let i2 := Slice.len opens
        let (b3, m1) ← budget.Meter.spend m i2
        if b3
        then
          let j := alloc.vec.Vec.len body.properties
          let self2 ←
            exposure.checks.Walk.enter_loop0
              { self1 with paths := { self1.paths with clock := m1 } } arena id
              body.properties j
          let i3 := Slice.len opens
          let self3 ← exposure.checks.Walk.enter_loop1 self2 arena opens i3
          let i4 := Slice.len opens
          exposure.checks.Walk.enter_loop2 self3 id opens i4
        else ok { self1 with paths := { self1.paths with clock := m1 } }
      else ok { self1 with paths := { self1.paths with clock := m } }
    else ok { self with bodies := i }

def exposure.crossing.Crossings.record
  (self : exposure.crossing.Crossings) (access : exposure.Exposure)
  (i : Std.Usize) (c : exposure.crossing.Selected) :
  Result exposure.crossing.Crossings
  := do
  let p ← exposure.crossing.Crossings.path self i
  let i1 := alloc.vec.Vec.len p.checks
  if i1 >= self.limit
  then ok self
  else
    let s := alloc.vec.Vec.deref access.members
    let i2 := c.member
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec exposure.Requirement)) s i2
    match o with
    | none => ok self
    | some list =>
      let i3 := alloc.vec.Vec.len list
      let (b, m) ← budget.Meter.spend self.clock i3
      if b
      then
        let s1 := alloc.vec.Vec.deref list
        let iter ← core.slice.Slice.iter s1
        let (i4, fresh) ←
          exposure.crossing.Crossings.record_loop iter self.owners i false
        if fresh
        then
          let (p1, edit_back) ←
            exposure.crossing.Crossings.edit
              { self with clock := m, owners := i4 } i
          let v ← alloc.vec.Vec.push p1.checks c
          ok (edit_back { p1 with checks := v })
        else ok { self with clock := m, owners := i4 }
      else ok { self with clock := m }

@[rust_loop]
def exposure.crossing.Crossings.cross_loop
  (k : Std.Usize) (self : exposure.crossing.Crossings)
  (access : exposure.Exposure) (i : Std.Usize) («from» : Std.Usize) :
  Result exposure.crossing.Crossings
  := do
  let o ← exposure.crossing.Crossings.check self «from» k
  match o with
  | none => ok self
  | some c =>
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let self1 ←
        exposure.crossing.Crossings.record { self with clock := m } access i c
      let k1 ← lift (core.num.Usize.saturating_add k 1#usize)
      exposure.crossing.Crossings.cross_loop k1 self1 access i «from»
    else ok { self with clock := m }
partial_fixpoint

def exposure.crossing.Crossings.cross
  (self : exposure.crossing.Crossings) (access : exposure.Exposure)
  (i : Std.Usize) («from» : Std.Usize) :
  Result exposure.crossing.Crossings
  := do
  let p ← exposure.crossing.Crossings.path self «from»
  if p.finished
  then exposure.crossing.Crossings.cross_loop 0#usize self access i «from»
  else ok self

def exposure.crossing.Crossings.advance
  (self : exposure.crossing.Crossings) (arena : graph.Graph)
  (around : signature.roles.References) (access : exposure.Exposure)
  (i : Std.Usize) (id : graph.Instance) :
  Result (Bool × exposure.crossing.Crossings)
  := do
  let p ← exposure.crossing.Crossings.path self i
  let o ← exposure.crossing.Crossings.begun self id p.view
  let self1 ←
    match o with
    | none => ok self
    | some «from» => exposure.crossing.Crossings.cross self access i «from»
  let «end» ←
    exposure.crossing.Crossings.structure self1 arena around id p.view
  let (p1, edit_back) ← exposure.crossing.Crossings.edit self1 i
  let (o1, p2) ← walk.Pending.pop p1.steps
  match o1 with
  | none =>
    let self2 := edit_back { p1 with steps := p2 }
    let (p3, edit_back1) ← exposure.crossing.Crossings.edit self2 i
    let self3 := edit_back1 { p3 with «at» := «end», finished := true }
    ok (false, self3)
  | some step =>
    match «end» with
    | none =>
      let self2 := edit_back { p1 with steps := p2 }
      let (p3, edit_back1) ← exposure.crossing.Crossings.edit self2 i
      let self3 := edit_back1 { p3 with «at» := none, finished := true }
      ok (false, self3)
    | some owner =>
      let self2 := edit_back { p1 with steps := p2 }
      let o2 ←
        exposure.crossing.Crossings.select self2 arena around i owner step
      match o2 with
      | none =>
        let (p3, edit_back1) ← exposure.crossing.Crossings.edit self2 i
        let self3 := edit_back1 { p3 with «at» := none, finished := true }
        ok (false, self3)
      | some c =>
        let self3 ← exposure.crossing.Crossings.record self2 access i c
        let p3 ← graph.Graph.property arena c.member
        let (p4, edit_back1) ← exposure.crossing.Crossings.edit self3 i
        let self4 := edit_back1 { p4 with «at» := (some p3.body) }
        ok (true, self4)

@[rust_loop]
def exposure.crossing.Crossings.run_loop
  (work : walk.Pending Std.Usize) (self : exposure.crossing.Crossings)
  (arena : graph.Graph) (s : scope.Scopes) (f : structure.Facts)
  (m : overlay.Map) (access : exposure.Exposure) :
  Result exposure.crossing.Crossings
  := do
  let (o, work1) ← walk.Pending.pop work
  match o with
  | none => ok self
  | some i =>
    let (b, m1) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let p ← exposure.crossing.Crossings.path { self with clock := m1 } i
      match p.at with
      | none =>
        exposure.crossing.Crossings.run_loop work1 { self with clock := m1 }
          arena s f m access
      | some id =>
        if p.finished
        then
          exposure.crossing.Crossings.run_loop work1 { self with clock := m1 }
            arena s f m access
        else
          let o1 ← exposure.crossing.referred arena id
          match o1 with
          | none =>
            let (b1, self1) ←
              exposure.crossing.Crossings.advance { self with clock := m1 }
                arena { scopes := s, facts := f, map := m } access i id
            if b1
            then
              let work2 ← walk.Pending.push work1 i
              exposure.crossing.Crossings.run_loop work2 self1 arena s f m
                access
            else
              exposure.crossing.Crossings.run_loop work1 self1 arena s f m
                access
          | some target =>
            let o2 ←
              exposure.crossing.Crossings.begun { self with clock := m1 } id
                p.view
            let b1 := core.option.Option.is_none o2
            if b1
            then
              let (next, self1) ←
                exposure.crossing.Crossings.begin { self with clock := m1 }
                  arena { scopes := s, facts := f, map := m } target
                  p.view false
              let i1 ← exposure.crossing.tag p.view
              let (_, i2) ← scope.Index.insert self1.known id i1 next
              let work2 ← walk.Pending.push work1 i
              let work3 ← walk.Pending.push work2 next
              exposure.crossing.Crossings.run_loop work3
                { self1 with known := i2 } arena s f m access
            else
              let (b2, self1) ←
                exposure.crossing.Crossings.advance { self with clock := m1 }
                  arena { scopes := s, facts := f, map := m } access i id
              if b2
              then
                let work2 ← walk.Pending.push work1 i
                exposure.crossing.Crossings.run_loop work2 self1 arena s f m
                  access
              else
                exposure.crossing.Crossings.run_loop work1 self1 arena s f m
                  access
    else ok { self with clock := m1 }
partial_fixpoint

def exposure.crossing.Crossings.run
  (self : exposure.crossing.Crossings) (arena : graph.Graph)
  (around : signature.roles.References) (access : exposure.Exposure)
  (first : Std.Usize) :
  Result exposure.crossing.Crossings
  := do
  let work ← walk.Pending.new Std.Usize
  let work1 ← walk.Pending.push work first
  exposure.crossing.Crossings.run_loop work1 self arena around.scopes
    around.facts around.map access

def exposure.crossing.Crossings.place
  (self : exposure.crossing.Crossings) (arena : graph.Graph)
  (around : signature.roles.References) (access : exposure.Exposure)
  (id : graph.Instance) (view : exposure.crossing.View) :
  Result ((Option graph.Instance) × exposure.crossing.Crossings)
  := do
  let o ← exposure.crossing.referred arena id
  let (self1, id1) ←
    match o with
    | none => ok (self, id)
    | some target =>
      do
      let o1 ← exposure.crossing.Crossings.begun self id view
      let b := core.option.Option.is_none o1
      if b
      then
        let (i, self2) ←
          exposure.crossing.Crossings.begin self arena around target view false
        let i1 ← exposure.crossing.tag view
        let (_, i2) ← scope.Index.insert self2.known id i1 i
        let self3 ←
          exposure.crossing.Crossings.run { self2 with known := i2 } arena
            around access i
        ok (self3, id)
      else ok (self, id)
  let o1 ← exposure.crossing.Crossings.structure self1 arena around id1 view
  ok (o1, self1)

def exposure.checks.Walk.stride
  (self : exposure.checks.Walk) (arena : graph.Graph)
  (around : signature.roles.References) (access : exposure.Exposure)
  (site : graph.Instance) («from» : graph.Instance)
  (edges : walk.Pending graph.Node) :
  Result (((Option graph.Instance) × (Option exposure.checks.Denied)) ×
    exposure.checks.Walk × (walk.Pending graph.Node))
  := do
  let (o, edges1) ← walk.Pending.pop edges
  match o with
  | none => ok ((none, none), self, edges1)
  | some read =>
    let e ← graph.Graph.expr arena read
    match e.term with
    | graph.Term.Number _ => ok ((none, none), self, edges1)
    | graph.Term.Text _ _ => ok ((none, none), self, edges1)
    | graph.Term.Boolean _ => ok ((none, none), self, edges1)
    | graph.Term.Empty => ok ((none, none), self, edges1)
    | graph.Term.Read _ => ok ((none, none), self, edges1)
    | graph.Term.Parameter _ => ok ((none, none), self, edges1)
    | graph.Term.Hole => ok ((none, none), self, edges1)
    | graph.Term.Grace _ _ _ => ok ((none, none), self, edges1)
    | graph.Term.Block _ => ok ((none, none), self, edges1)
    | graph.Term.Capture _ => ok ((none, none), self, edges1)
    | graph.Term.List _ => ok ((none, none), self, edges1)
    | graph.Term.Call _ _ => ok ((none, none), self, edges1)
    | graph.Term.Dot receiver member _ _ _ =>
      let (o1, c) ←
        exposure.crossing.Crossings.place self.paths arena around access
          «from» exposure.crossing.View.Fixed
      match o1 with
      | none => ok ((none, none), { self with paths := c }, edges1)
      | some owner =>
        let o2 ← scope.Scopes.member around.scopes owner member
        match o2 with
        | none =>
          let b ← structure.Facts.branch_member around.facts owner member
          if b
          then
            let d ← exposure.checks.branch_only read receiver member
            ok ((none, some d), { self with paths := c }, edges1)
          else ok ((none, none), { self with paths := c }, edges1)
        | some m =>
          let b ←
            exposure.crossing.Crossings.usable c arena around m
              exposure.crossing.View.Fixed
          if b
          then
            let issue ←
              exposure.checks.Exposure.denial access arena site m read receiver
                false
            let b1 := core.option.Option.is_some issue
            if b1
            then ok ((none, issue), { self with paths := c }, edges1)
            else
              let p ← graph.Graph.property arena m
              ok ((some p.body, none), { self with paths := c }, edges1)
          else ok ((none, none), { self with paths := c }, edges1)
    | graph.Term.Select _ _ => ok ((none, none), self, edges1)
    | graph.Term.Spread _ _ => ok ((none, none), self, edges1)
    | graph.Term.Unary _ _ => ok ((none, none), self, edges1)
    | graph.Term.Binary _ _ _ => ok ((none, none), self, edges1)
    | graph.Term.Comparison _ _ => ok ((none, none), self, edges1)

@[rust_loop]
def exposure.checks.Walk.waiting_loop
  («at» : Option graph.Instance) (self : exposure.checks.Walk)
  (arena : graph.Graph) (s : scope.Scopes) (f : structure.Facts)
  (m : overlay.Map) (access : exposure.Exposure) (site : graph.Instance)
  (edges : walk.Pending graph.Node) (issue : Option exposure.checks.Denied) :
  Result (exposure.checks.Walk × (walk.Pending graph.Node) × (Option
    exposure.checks.Denied))
  := do
  match «at» with
  | none => ok (self, edges, issue)
  | some «from» =>
    let ((next, found), self1, edges1) ←
      exposure.checks.Walk.stride self arena
        { scopes := s, facts := f, map := m } access site «from» edges
    exposure.checks.Walk.waiting_loop next self1 arena s f m access site edges1
      found
partial_fixpoint

def exposure.checks.Walk.waiting
  (self : exposure.checks.Walk) (arena : graph.Graph)
  (around : signature.roles.References) (access : exposure.Exposure)
  (site : graph.Instance) (start : graph.Node)
  (edges : walk.Pending graph.Node) :
  Result (exposure.checks.Walk × (walk.Pending graph.Node))
  := do
  let «at» ← exposure.crossing.denoted arena around start
  let (self1, edges1, issue) ←
    exposure.checks.Walk.waiting_loop «at» self arena around.scopes
      around.facts around.map access site edges none
  let self2 ← exposure.checks.Walk.note self1 issue
  ok (self2, edges1)

def exposure.checks.Walk.dotted
  (self : exposure.checks.Walk) (arena : graph.Graph)
  (around : signature.roles.References) (access : exposure.Exposure)
  (site : graph.Instance) (outer : graph.Node) (receiver : graph.Node) :
  Result exposure.checks.Walk
  := do
  let start ← exposure.crossing.head arena receiver
  let e ← graph.Graph.expr arena start
  let b ←
    match e.term with
    | graph.Term.Number _ => ok false
    | graph.Term.Text _ _ => ok false
    | graph.Term.Boolean _ => ok false
    | graph.Term.Empty => ok false
    | graph.Term.Read _ => ok true
    | graph.Term.Parameter _ => ok false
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
  if b
  then
    let path ← exposure.checks.edges arena outer receiver
    let l ← scope.Scopes.level around.scopes site
    let self1 ←
      if l.region != 0#usize
      then
        do
        let (self2, _) ←
          exposure.checks.Walk.waiting self arena around access site start path
        ok self2
      else
        do
        let o ←
          exposure.checks.Exposure.provided access arena around self.targets
            site start
        match o with
        | none =>
          let (o1, _) ←
            exposure.checks.Exposure.steps access arena around site path
          exposure.checks.Walk.note self o1
        | some d =>
          let v ← alloc.vec.Vec.push self.denied d
          ok { self with denied := v }
    let b1 ←
      match e.term with
      | graph.Term.Number _ => ok false
      | graph.Term.Text _ _ => ok false
      | graph.Term.Boolean _ => ok false
      | graph.Term.Empty => ok false
      | graph.Term.Read _ => ok false
      | graph.Term.Parameter _ => ok false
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
      let p ←
        walk.Pending.push self1.work (exposure.checks.Task.Expression site
          start)
      ok { self1 with work := p }
    else ok self1
  else
    let p ←
      walk.Pending.push self.work (exposure.checks.Task.Expression site
        receiver)
    ok { self with work := p }

def exposure.checks.Walk.visit
  (self : exposure.checks.Walk) (arena : graph.Graph)
  (around : signature.roles.References) (access : exposure.Exposure)
  (site : graph.Instance) (n : graph.Node) :
  Result exposure.checks.Walk
  := do
  let (b, i) ← scope.Index.insert self.nodes site n ()
  if b
  then
    let e ← graph.Graph.expr arena n
    match e.term with
    | graph.Term.Number _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Text _ _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Boolean _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Empty =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Read _ =>
      let issue ←
        exposure.checks.Exposure.provided access arena around self.targets site
          n
      exposure.checks.Walk.note { self with nodes := i } issue
    | graph.Term.Parameter _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Hole =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Grace _ _ _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Block id =>
      let p ← walk.Pending.push self.work (exposure.checks.Task.Body id)
      ok { self with work := p, nodes := i }
    | graph.Term.Capture _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.List _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Call f args =>
      let self1 ←
        exposure.checks.Walk.rows { self with nodes := i } arena site args
      let p ←
        walk.Pending.push self1.work (exposure.checks.Task.Expression site f)
      ok { self1 with work := p }
    | graph.Term.Dot receiver _ _ arguments _ =>
      let self1 ←
        match arguments with
        | none => ok { self with nodes := i }
        | some args =>
          exposure.checks.Walk.rows { self with nodes := i } arena site args
      exposure.checks.Walk.dotted self1 arena around access site n receiver
    | graph.Term.Select _ _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Spread _ _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Unary _ _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Binary _ _ _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
    | graph.Term.Comparison _ _ =>
      let p ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n
          0#usize)
      ok { self with work := p, nodes := i }
  else ok { self with nodes := i }

def exposure.crossing.Crossings.follow
  (self : exposure.crossing.Crossings) (arena : graph.Graph)
  (around : signature.roles.References) (access : exposure.Exposure)
  (n : graph.Node) (view : exposure.crossing.View) («public» : Bool) :
  Result (Std.Usize × exposure.crossing.Crossings)
  := do
  let (i, self1) ←
    exposure.crossing.Crossings.begin self arena around n view «public»
  let self2 ← exposure.crossing.Crossings.run self1 arena around access i
  ok (i, self2)

def exposure.checks.Walk.step
  (self : exposure.checks.Walk) (arena : graph.Graph)
  (around : signature.roles.References) (access : exposure.Exposure)
  (task : exposure.checks.Task) :
  Result exposure.checks.Walk
  := do
  match task with
  | exposure.checks.Task.Body id =>
    exposure.checks.Walk.enter self arena around.scopes id
  | exposure.checks.Task.Expression site n =>
    exposure.checks.Walk.visit self arena around access site n
  | exposure.checks.Task.Children site n i =>
    let e ← graph.Graph.expr arena n
    let o ← walk.child arena e.term i
    match o with
    | none => ok self
    | some p =>
      let (next, _) := p
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      let p1 ←
        walk.Pending.push self.work (exposure.checks.Task.Children site n i1)
      let p2 ←
        walk.Pending.push p1 (exposure.checks.Task.Expression site next)
      ok { self with work := p2 }
  | exposure.checks.Task.Opening site n =>
    let l ← scope.Scopes.level around.scopes site
    let view ←
      if l.region = 0#usize
      then ok exposure.crossing.View.Settled
      else ok exposure.crossing.View.Fixed
    let (path, c) ←
      exposure.crossing.Crossings.follow self.paths arena around access n view
        true
    let o ←
      exposure.checks.Walk.refused { self with paths := c } arena access site n
        path
    exposure.checks.Walk.note { self with paths := c } o

def exposure.clause.Clause.slots
  (self : exposure.clause.Clause) (arena : graph.Graph) (rows : graph.Rows)
  (work : walk.Pending graph.Node) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let items ← graph.Graph.bundle_items arena rows
  let i := Slice.len items
  let (b, m) ← budget.Meter.spend self.paths.clock i
  if b
  then
    let iter ←
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
        items
    let work1 ← exposure.clause.Clause.slots_loop iter work
    ok ({ self with paths := { self.paths with clock := m } }, work1)
  else ok ({ self with paths := { self.paths with clock := m } }, work)

@[rust_loop]
def exposure.clause.Clause.expression_loop0
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (n : graph.Number) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.Number n) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop0 i1
        { self with paths := { self.paths with clock := m } } arena work1 n
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop1
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (n : graph.Name) (b : Bool) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.Text n b) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b1, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b1
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop1 i1
        { self with paths := { self.paths with clock := m } } arena work1 n b
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop2
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (b : Bool) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.Boolean b) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b1, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b1
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop2 i1
        { self with paths := { self.paths with clock := m } } arena work1 b
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop3
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena graph.Term.Empty i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop3 i1
        { self with paths := { self.paths with clock := m } } arena work1
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop4
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena graph.Term.Hole i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop4 i1
        { self with paths := { self.paths with clock := m } } arena work1
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop5
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (n : graph.Node) (i1 : Std.Usize)
  (i2 : Std.Usize) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.Grace n i1 i2) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i3 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop5 i3
        { self with paths := { self.paths with clock := m } } arena work1 n i1
        i2
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop6
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (r : graph.Rows) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.Capture r) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop6 i1
        { self with paths := { self.paths with clock := m } } arena work1 r
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop7
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (r : graph.Rows) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.List r) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop7 i1
        { self with paths := { self.paths with clock := m } } arena work1 r
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop8
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (n : graph.Node) (r : graph.Rows) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.Call n r) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop8 i1
        { self with paths := { self.paths with clock := m } } arena work1 n r
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop9
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (n : graph.Node) (r : graph.Rows) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.Select n r) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop9 i1
        { self with paths := { self.paths with clock := m } } arena work1 n r
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop10
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (n : graph.Node) (o : Option graph.Site) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o1 ← walk.child arena (graph.Term.Spread n o) i
  match o1 with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop10 i1
        { self with paths := { self.paths with clock := m } } arena work1 n o
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop11
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (k : lexer.Kind) (n : graph.Node) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.Unary k n) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop11 i1
        { self with paths := { self.paths with clock := m } } arena work1 k n
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop12
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (k : lexer.Kind) (n : graph.Node)
  (n1 : graph.Node) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.Binary k n n1) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop12 i1
        { self with paths := { self.paths with clock := m } } arena work1 k n
        n1
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.expression_loop13
  (i : Std.Usize) (self : exposure.clause.Clause) (arena : graph.Graph)
  (work : walk.Pending graph.Node) (n : graph.Node) (c : graph.Chain) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let o ← walk.child arena (graph.Term.Comparison n c) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (next, _) := p
    let (b, m) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work next
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.clause.Clause.expression_loop13 i1
        { self with paths := { self.paths with clock := m } } arena work1 n c
    else ok ({ self with paths := { self.paths with clock := m } }, work)
partial_fixpoint

def exposure.clause.Clause.expression
  (self : exposure.clause.Clause) (arena : graph.Graph)
  (around : signature.roles.References) (text : exposure.clause.Text)
  (n : graph.Node) (work : walk.Pending graph.Node) :
  Result (exposure.clause.Clause × (walk.Pending graph.Node))
  := do
  let e ← graph.Graph.expr arena n
  match e.term with
  | graph.Term.Number n1 =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop0 0#usize self arena work n1
  | graph.Term.Text n1 b =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b1 := core.option.Option.is_some o
    if b1
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop1 0#usize self arena work n1 b
  | graph.Term.Boolean b =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b1 := core.option.Option.is_some o
    if b1
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop2 0#usize self arena work b
  | graph.Term.Empty =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop3 0#usize self arena work
  | graph.Term.Read _ =>
    let self1 ← exposure.clause.Clause.reading self arena around text n false
    ok (self1, work)
  | graph.Term.Parameter «name» =>
    let self1 ←
      exposure.clause.Clause.parameter self arena around.scopes text.site
        «name» text.reader
    ok (self1, work)
  | graph.Term.Hole =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop4 0#usize self arena work
  | graph.Term.Grace n1 i i1 =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else
      exposure.clause.Clause.expression_loop5 0#usize self arena work n1 i i1
  | graph.Term.Block _ => ok (self, work)
  | graph.Term.Capture r =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop6 0#usize self arena work r
  | graph.Term.List r =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop7 0#usize self arena work r
  | graph.Term.Call n1 r =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop8 0#usize self arena work n1 r
  | graph.Term.Dot receiver _ _ arguments fallback =>
    let e1 ← graph.Graph.expr arena receiver
    let b ←
      match e1.term with
      | graph.Term.Number _ => ok false
      | graph.Term.Text _ _ => ok false
      | graph.Term.Boolean _ => ok false
      | graph.Term.Empty => ok false
      | graph.Term.Read _ => ok true
      | graph.Term.Parameter _ => ok false
      | graph.Term.Hole => ok false
      | graph.Term.Grace _ _ _ => ok false
      | graph.Term.Block _ => ok false
      | graph.Term.Capture _ => ok false
      | graph.Term.List _ => ok false
      | graph.Term.Call _ _ => ok false
      | graph.Term.Dot _ _ _ _ _ => ok false
      | graph.Term.Select _ _ => ok false
      | graph.Term.Spread _ _ => ok false
      | graph.Term.Unary _ _ => ok false
      | graph.Term.Binary _ _ _ => ok false
      | graph.Term.Comparison _ _ => ok false
    let (self1, work1) ←
      if b
      then
        do
        let self2 ←
          exposure.clause.Clause.reading self arena around text receiver true
        ok (self2, work)
      else do
           let work2 ← walk.Pending.push work receiver
           ok (self, work2)
    let p ← overlay.Map.at around.map n
    let b1 ← exposure.collect.reads_fallback p.route
    let work2 ← if b1
                  then walk.Pending.push work1 fallback
                  else ok work1
    match arguments with
    | none => ok (self1, work2)
    | some args => exposure.clause.Clause.slots self1 arena args work2
  | graph.Term.Select n1 r =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop9 0#usize self arena work n1 r
  | graph.Term.Spread n1 o =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o1 ← modules.directive arena p.name n
    let b := core.option.Option.is_some o1
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop10 0#usize self arena work n1 o
  | graph.Term.Unary k n1 =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop11 0#usize self arena work k n1
  | graph.Term.Binary k n1 n2 =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else
      exposure.clause.Clause.expression_loop12 0#usize self arena work k n1 n2
  | graph.Term.Comparison n1 c =>
    let p ← graph.Graph.property arena around.facts.prelude.directive
    let o ← modules.directive arena p.name n
    let b := core.option.Option.is_some o
    if b
    then
      let self1 ← exposure.clause.Clause.change self text.reader.value
      ok (self1, work)
    else exposure.clause.Clause.expression_loop13 0#usize self arena work n1 c

@[rust_loop]
def exposure.clause.Clause.rows_loop
  (work : walk.Pending graph.Node) (self : exposure.clause.Clause)
  (arena : graph.Graph) (s : scope.Scopes) (f : structure.Facts)
  (m : overlay.Map) (text : exposure.clause.Text) :
  Result exposure.clause.Clause
  := do
  let (o, work1) ← walk.Pending.pop work
  match o with
  | none => ok self
  | some n =>
    let (b, m1) ← budget.Meter.spend self.paths.clock 1#usize
    if b
    then
      let i := text.container
      let (b1, i1) ← scope.Index.insert self.seen i n ()
      if b1
      then
        let (self1, work2) ←
          exposure.clause.Clause.expression
            { self with seen := i1, paths := { self.paths with clock := m1 } }
            arena { scopes := s, facts := f, map := m } text n work1
        exposure.clause.Clause.rows_loop work2 self1 arena s f m text
      else
        exposure.clause.Clause.rows_loop work1
          { self with seen := i1, paths := { self.paths with clock := m1 } }
          arena s f m text
    else ok { self with paths := { self.paths with clock := m1 } }
partial_fixpoint

def exposure.clause.Clause.rows
  (self : exposure.clause.Clause) (arena : graph.Graph)
  (around : signature.roles.References) (text : exposure.clause.Text)
  (first : graph.Node) :
  Result exposure.clause.Clause
  := do
  let work ← walk.Pending.new graph.Node
  let work1 ← walk.Pending.push work first
  exposure.clause.Clause.rows_loop work1 self arena around.scopes around.facts
    around.map text

@[rust_loop]
def exposure.clause.Clause.written_loop0
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.clause.Clause)
  (arena : graph.Graph) (s : scope.Scopes) (i : graph.Instance)
  (i1 : graph.Instance) (m : graph.Member) (n : graph.Name) (n1 : graph.Name)
  (n2 : graph.Name) (n3 : graph.Name) (v : alloc.vec.Vec structure.Summary)
  (v1 : alloc.vec.Vec structure.Reference) (b : Bool) (i2 : scope.Index Unit)
  (i3 : scope.Index Unit) (i4 : scope.Index Unit)
  (i5 : scope.Index graph.Member) (i6 : scope.Index graph.Member)
  (o : structure.opens.Offers) (b1 : Bool) (m1 : overlay.Map)
  (i7 : graph.Instance) (i8 : graph.Instance) (p : exposure.clause.Piece)
  (b2 : Bool) :
  Result exposure.clause.Clause
  := do
  let (o1, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o1 with
  | none => ok self
  | some n4 =>
    let self1 ←
      exposure.clause.Clause.rows self arena
        {
          scopes := s,
          facts :=
            {
              prelude :=
                {
                  owner := i,
                  math := i1,
                  directive := m,
                  string := n,
                  algorithm := n1,
                  invoke := n2,
                  arguments := n3
                },
              summaries := v,
              references := v1,
              settled := b,
              candidates := i2,
              absent := i3,
              branch_names := i4,
              recovered := i5,
              offered := i6,
              offers := o,
              spreads := b1
            },
          map := m1
        } { site := i7, container := i8, reader := p, refused := b2 } n4
    exposure.clause.Clause.written_loop0 iter1 self1 arena s i i1 m n n1 n2 n3
      v v1 b i2 i3 i4 i5 i6 o b1 m1 i7 i8 p b2
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.written_loop1
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.clause.Clause)
  (arena : graph.Graph) (s : scope.Scopes) (i : graph.Instance)
  (i1 : graph.Instance) (m : graph.Member) (n : graph.Name) (n1 : graph.Name)
  (n2 : graph.Name) (n3 : graph.Name) (v : alloc.vec.Vec structure.Summary)
  (v1 : alloc.vec.Vec structure.Reference) (b : Bool) (i2 : scope.Index Unit)
  (i3 : scope.Index Unit) (i4 : scope.Index Unit)
  (i5 : scope.Index graph.Member) (i6 : scope.Index graph.Member)
  (o : structure.opens.Offers) (b1 : Bool) (m1 : overlay.Map)
  (i7 : graph.Instance) (i8 : graph.Instance) (p : exposure.clause.Piece)
  (b2 : Bool) :
  Result exposure.clause.Clause
  := do
  let (o1, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o1 with
  | none => ok self
  | some n4 =>
    let self1 ←
      exposure.clause.Clause.rows self arena
        {
          scopes := s,
          facts :=
            {
              prelude :=
                {
                  owner := i,
                  math := i1,
                  directive := m,
                  string := n,
                  algorithm := n1,
                  invoke := n2,
                  arguments := n3
                },
              summaries := v,
              references := v1,
              settled := b,
              candidates := i2,
              absent := i3,
              branch_names := i4,
              recovered := i5,
              offered := i6,
              offers := o,
              spreads := b1
            },
          map := m1
        } { site := i7, container := i8, reader := p, refused := b2 } n4
    exposure.clause.Clause.written_loop1 iter1 self1 arena s i i1 m n n1 n2 n3
      v v1 b i2 i3 i4 i5 i6 o b1 m1 i7 i8 p b2
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.written_loop2
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.clause.Clause)
  (arena : graph.Graph) (s : scope.Scopes) (i : graph.Instance)
  (i1 : graph.Instance) (m : graph.Member) (n : graph.Name) (n1 : graph.Name)
  (n2 : graph.Name) (n3 : graph.Name) (v : alloc.vec.Vec structure.Summary)
  (v1 : alloc.vec.Vec structure.Reference) (b : Bool) (i2 : scope.Index Unit)
  (i3 : scope.Index Unit) (i4 : scope.Index Unit)
  (i5 : scope.Index graph.Member) (i6 : scope.Index graph.Member)
  (o : structure.opens.Offers) (b1 : Bool) (m1 : overlay.Map)
  (i7 : graph.Instance) (i8 : graph.Instance) (p : exposure.clause.Piece)
  (b2 : Bool) :
  Result exposure.clause.Clause
  := do
  let (o1, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o1 with
  | none => ok self
  | some n4 =>
    let self1 ←
      exposure.clause.Clause.rows self arena
        {
          scopes := s,
          facts :=
            {
              prelude :=
                {
                  owner := i,
                  math := i1,
                  directive := m,
                  string := n,
                  algorithm := n1,
                  invoke := n2,
                  arguments := n3
                },
              summaries := v,
              references := v1,
              settled := b,
              candidates := i2,
              absent := i3,
              branch_names := i4,
              recovered := i5,
              offered := i6,
              offers := o,
              spreads := b1
            },
          map := m1
        } { site := i7, container := i8, reader := p, refused := b2 } n4
    exposure.clause.Clause.written_loop2 iter1 self1 arena s i i1 m n n1 n2 n3
      v v1 b i2 i3 i4 i5 i6 o b1 m1 i7 i8 p b2
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.written_loop3
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.clause.Clause)
  (arena : graph.Graph) (s : scope.Scopes) (i : graph.Instance)
  (i1 : graph.Instance) (m : graph.Member) (n : graph.Name) (n1 : graph.Name)
  (n2 : graph.Name) (n3 : graph.Name) (v : alloc.vec.Vec structure.Summary)
  (v1 : alloc.vec.Vec structure.Reference) (b : Bool) (i2 : scope.Index Unit)
  (i3 : scope.Index Unit) (i4 : scope.Index Unit)
  (i5 : scope.Index graph.Member) (i6 : scope.Index graph.Member)
  (o : structure.opens.Offers) (b1 : Bool) (m1 : overlay.Map)
  (i7 : graph.Instance) (i8 : graph.Instance) (p : exposure.clause.Piece)
  (b2 : Bool) :
  Result exposure.clause.Clause
  := do
  let (o1, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o1 with
  | none => ok self
  | some n4 =>
    let self1 ←
      exposure.clause.Clause.rows self arena
        {
          scopes := s,
          facts :=
            {
              prelude :=
                {
                  owner := i,
                  math := i1,
                  directive := m,
                  string := n,
                  algorithm := n1,
                  invoke := n2,
                  arguments := n3
                },
              summaries := v,
              references := v1,
              settled := b,
              candidates := i2,
              absent := i3,
              branch_names := i4,
              recovered := i5,
              offered := i6,
              offers := o,
              spreads := b1
            },
          map := m1
        } { site := i7, container := i8, reader := p, refused := b2 } n4
    exposure.clause.Clause.written_loop3 iter1 self1 arena s i i1 m n n1 n2 n3
      v v1 b i2 i3 i4 i5 i6 o b1 m1 i7 i8 p b2
partial_fixpoint

@[rust_loop]
def exposure.clause.Clause.written_loop4
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.clause.Clause)
  (arena : graph.Graph) (s : scope.Scopes) (i : graph.Instance)
  (i1 : graph.Instance) (m : graph.Member) (n : graph.Name) (n1 : graph.Name)
  (n2 : graph.Name) (n3 : graph.Name) (v : alloc.vec.Vec structure.Summary)
  (v1 : alloc.vec.Vec structure.Reference) (b : Bool) (i2 : scope.Index Unit)
  (i3 : scope.Index Unit) (i4 : scope.Index Unit)
  (i5 : scope.Index graph.Member) (i6 : scope.Index graph.Member)
  (o : structure.opens.Offers) (b1 : Bool) (m1 : overlay.Map)
  (i7 : graph.Instance) (i8 : graph.Instance) (p : exposure.clause.Piece)
  (b2 : Bool) :
  Result exposure.clause.Clause
  := do
  let (o1, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o1 with
  | none => ok self
  | some n4 =>
    let self1 ←
      exposure.clause.Clause.rows self arena
        {
          scopes := s,
          facts :=
            {
              prelude :=
                {
                  owner := i,
                  math := i1,
                  directive := m,
                  string := n,
                  algorithm := n1,
                  invoke := n2,
                  arguments := n3
                },
              summaries := v,
              references := v1,
              settled := b,
              candidates := i2,
              absent := i3,
              branch_names := i4,
              recovered := i5,
              offered := i6,
              offers := o,
              spreads := b1
            },
          map := m1
        } { site := i7, container := i8, reader := p, refused := b2 } n4
    exposure.clause.Clause.written_loop4 iter1 self1 arena s i i1 m n n1 n2 n3
      v v1 b i2 i3 i4 i5 i6 o b1 m1 i7 i8 p b2
partial_fixpoint

def exposure.clause.Clause.written
  (self : exposure.clause.Clause) (arena : graph.Graph)
  (around : signature.roles.References) (text : exposure.clause.Text) :
  Result exposure.clause.Clause
  := do
  let body ← graph.Graph.body arena text.container
  let p ← graph.Graph.property arena around.facts.prelude.directive
  let b ← modules.discover.holding arena text.container p.name
  if b
  then exposure.clause.Clause.change self text.reader.value
  else
    match body.kind with
    | graph.Definition.Inferred =>
      let s ← graph.Graph.bundle_items arena body.output
      let iter ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          s
      exposure.clause.Clause.written_loop0 iter self arena around.scopes
        around.facts.prelude.owner around.facts.prelude.math
        around.facts.prelude.directive around.facts.prelude.string
        around.facts.prelude.algorithm around.facts.prelude.invoke
        around.facts.prelude.arguments around.facts.summaries
        around.facts.references around.facts.settled around.facts.candidates
        around.facts.absent around.facts.branch_names around.facts.recovered
        around.facts.offered around.facts.offers around.facts.spreads
        around.map text.site text.container text.reader text.refused
    | graph.Definition.Written =>
      let s ← graph.Graph.bundle_items arena body.output
      let iter ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          s
      exposure.clause.Clause.written_loop1 iter self arena around.scopes
        around.facts.prelude.owner around.facts.prelude.math
        around.facts.prelude.directive around.facts.prelude.string
        around.facts.prelude.algorithm around.facts.prelude.invoke
        around.facts.prelude.arguments around.facts.summaries
        around.facts.references around.facts.settled around.facts.candidates
        around.facts.absent around.facts.branch_names around.facts.recovered
        around.facts.offered around.facts.offers around.facts.spreads
        around.map text.site text.container text.reader text.refused
    | graph.Definition.Branch =>
      let s ← graph.Graph.bundle_items arena body.output
      let iter ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          s
      exposure.clause.Clause.written_loop2 iter self arena around.scopes
        around.facts.prelude.owner around.facts.prelude.math
        around.facts.prelude.directive around.facts.prelude.string
        around.facts.prelude.algorithm around.facts.prelude.invoke
        around.facts.prelude.arguments around.facts.summaries
        around.facts.references around.facts.settled around.facts.candidates
        around.facts.absent around.facts.branch_names around.facts.recovered
        around.facts.offered around.facts.offers around.facts.spreads
        around.map text.site text.container text.reader text.refused
    | graph.Definition.Family =>
      let s ← graph.Graph.bundle_items arena body.output
      let iter ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          s
      exposure.clause.Clause.written_loop3 iter self arena around.scopes
        around.facts.prelude.owner around.facts.prelude.math
        around.facts.prelude.directive around.facts.prelude.string
        around.facts.prelude.algorithm around.facts.prelude.invoke
        around.facts.prelude.arguments around.facts.summaries
        around.facts.references around.facts.settled around.facts.candidates
        around.facts.absent around.facts.branch_names around.facts.recovered
        around.facts.offered around.facts.offers around.facts.spreads
        around.map text.site text.container text.reader text.refused
    | graph.Definition.Alias target _ _ =>
      exposure.clause.Clause.rows self arena around text target
    | graph.Definition.Native _ =>
      let s ← graph.Graph.bundle_items arena body.output
      let iter ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          s
      exposure.clause.Clause.written_loop4 iter self arena around.scopes
        around.facts.prelude.owner around.facts.prelude.math
        around.facts.prelude.directive around.facts.prelude.string
        around.facts.prelude.algorithm around.facts.prelude.invoke
        around.facts.prelude.arguments around.facts.summaries
        around.facts.references around.facts.settled around.facts.candidates
        around.facts.absent around.facts.branch_names around.facts.recovered
        around.facts.offered around.facts.offers around.facts.spreads
        around.map text.site text.container text.reader text.refused

@[rust_loop]
def exposure.clause.Clause.body_loop
  (iter : core.slice.iter.Iter graph.Instance) (self : exposure.clause.Clause)
  (arena : graph.Graph) (s : scope.Scopes) (f : structure.Facts)
  (m : overlay.Map) (id : graph.Instance) (refused : Bool) :
  Result exposure.clause.Clause
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some source =>
    let o1 ← exposure.clause.Clause.known self source
    match o1 with
    | none =>
      exposure.clause.Clause.body_loop iter1 self arena s f m id refused
    | some reader =>
      let self1 ←
        exposure.clause.Clause.written self arena
          { scopes := s, facts := f, map := m }
          { site := id, container := source, reader, refused }
      exposure.clause.Clause.body_loop iter1 self1 arena s f m id refused
partial_fixpoint

def exposure.clause.Clause.body
  (self : exposure.clause.Clause) (arena : graph.Graph)
  (around : signature.roles.References) (id : graph.Instance) (refused : Bool)
  :
  Result exposure.clause.Clause
  := do
  let o ← exposure.clause.Clause.known self id
  let self1 ←
    match o with
    | none => ok self
    | some reader =>
      exposure.clause.Clause.written self arena around
        { site := id, container := id, reader, refused }
  let v ← exposure.clause.holders arena id
  let s := alloc.vec.Vec.deref v
  let iter ← core.slice.Slice.iter s
  exposure.clause.Clause.body_loop iter self1 arena around.scopes around.facts
    around.map id refused

@[rust_loop]
def exposure.clause.Clause.opens_loop
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.clause.Clause)
  (arena : graph.Graph) (s : scope.Scopes) (f : structure.Facts)
  (m : overlay.Map) (access : exposure.Exposure) (id : graph.Instance)
  (targets : exposure.clause.Piece) :
  Result exposure.clause.Clause
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (i, c) ←
      exposure.crossing.Crossings.follow self.paths arena
        { scopes := s, facts := f, map := m } access n
        exposure.crossing.View.Written false
    let o1 ← exposure.crossing.Crossings.end c i
    let self1 ←
      match o1 with
      | none => exposure.clause.Clause.module { self with paths := c } s id
      | some provider =>
        exposure.clause.Clause.provide { self with paths := c } arena id
          provider
    let start ← exposure.crossing.head arena n
    let e ← graph.Graph.expr arena start
    let b ←
      match e.term with
      | graph.Term.Number _ => ok false
      | graph.Term.Text _ _ => ok false
      | graph.Term.Boolean _ => ok false
      | graph.Term.Empty => ok false
      | graph.Term.Read _ => ok true
      | graph.Term.Parameter _ => ok false
      | graph.Term.Hole => ok false
      | graph.Term.Grace _ _ _ => ok false
      | graph.Term.Block _ => ok false
      | graph.Term.Capture _ => ok false
      | graph.Term.List _ => ok false
      | graph.Term.Call _ _ => ok false
      | graph.Term.Dot _ _ _ _ _ => ok false
      | graph.Term.Select _ _ => ok false
      | graph.Term.Spread _ _ => ok false
      | graph.Term.Unary _ _ => ok false
      | graph.Term.Binary _ _ _ => ok false
      | graph.Term.Comparison _ _ => ok false
    if b
    then
      let o2 ←
        exposure.crossing.denoted arena { scopes := s, facts := f, map := m }
          start
      match o2 with
      | none =>
        exposure.clause.Clause.opens_loop iter1 self1 arena s f m access id
          targets
      | some body =>
        let o3 ← exposure.clause.Clause.known self1 body
        match o3 with
        | none =>
          exposure.clause.Clause.opens_loop iter1 self1 arena s f m access id
            targets
        | some «from» =>
          let self2 ← exposure.clause.Clause.read self1 «from» targets true
          exposure.clause.Clause.opens_loop iter1 self2 arena s f m access id
            targets
    else
      exposure.clause.Clause.opens_loop iter1 self1 arena s f m access id
        targets
partial_fixpoint

def exposure.clause.Clause.opens
  (self : exposure.clause.Clause) (arena : graph.Graph)
  (around : signature.roles.References) (access : exposure.Exposure)
  (id : graph.Instance) (targets : exposure.clause.Piece) :
  Result exposure.clause.Clause
  := do
  let a ← graph.Graph.body arena id
  let items ← graph.Graph.bundle_items arena a.opens
  let i := Slice.len items
  let (b, m) ← budget.Meter.spend self.paths.clock i
  if b
  then
    let iter ←
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
        items
    exposure.clause.Clause.opens_loop iter
      { self with paths := { self.paths with clock := m } } arena around.scopes
      around.facts around.map access id targets
  else ok { self with paths := { self.paths with clock := m } }

def exposure.clause.Clause.declare
  (self : exposure.clause.Clause) (arena : graph.Graph) (scopes : scope.Scopes)
  (id : graph.Instance) :
  Result exposure.clause.Clause
  := do
  let (own, self1) ← exposure.clause.Clause.enter self scopes id
  let (_, i) ← scope.Index.insert self1.pieces id 0#usize own
  let sources ← exposure.clause.holders arena id
  let i1 := alloc.vec.Vec.len sources
  let (b, m) ← budget.Meter.spend self1.paths.clock i1
  if b
  then
    let s := alloc.vec.Vec.deref sources
    let iter ← core.slice.Slice.iter s
    let (v, v1, i2, i3, i4, i5, i6, i7, i8, i9, p, c, own1) ←
      exposure.clause.Clause.declare_loop iter self1.changes self1.readers i
        self1.targets self1.lists self1.provided self1.modules self1.inside
        self1.under self1.seen self1.work { self1.paths with clock := m } own
    let a ← graph.Graph.body arena id
    let s1 ← graph.Graph.bundle_items arena a.opens
    let b1 ← core.slice.Slice.is_empty s1
    let (v2, v3, i10, i11, i12, i13, i14, i15, i16, i17, p1, c1) ←
      if b1
      then ok (v, v1, i2, i3, i4, i5, i6, i7, i8, i9, p, c)
      else
        do
        let (targets, self2) ←
          exposure.clause.Clause.piece
            {
              changes := v,
              readers := v1,
              pieces := i2,
              targets := i3,
              lists := i4,
              provided := i5,
              modules := i6,
              inside := i7,
              under := i8,
              seen := i9,
              work := p,
              paths := c
            }
        let self3 ← exposure.clause.Clause.read self2 targets own1 true
        let (_, i18) ← scope.Index.insert self3.targets id 0#usize targets
        ok (self3.changes, self3.readers, self3.pieces, i18, self3.lists,
          self3.provided, self3.modules, self3.inside, self3.under, self3.seen,
          self3.work, self3.paths)
    let (around, self2) ←
      exposure.clause.Clause.part
        {
          changes := v2,
          readers := v3,
          pieces := i10,
          targets := i11,
          lists := i12,
          provided := i13,
          modules := i14,
          inside := i15,
          under := i16,
          seen := i17,
          work := p1,
          paths := c1
        }
    let b2 ← exposure.clause.infers arena id
    let self3 ←
      if b2
      then exposure.clause.Clause.edge self2 own1.value around
      else ok self2
    let l ← scope.Scopes.level scopes id
    let self4 ←
      match l.parent with
      | none => ok self3
      | some parent =>
        do
        let o ← exposure.clause.Clause.list self3 parent
        match o with
        | none => ok self3
        | some outer => exposure.clause.Clause.edge self3 outer around
    let (_, i18) ← scope.Index.insert self4.lists id 0#usize around
    ok { self4 with lists := i18 }
  else ok { self1 with pieces := i, paths := { self1.paths with clock := m } }

@[rust_loop]
def exposure.clause.read_loop0
  (iter : core.slice.iter.Iter graph.Instance) (arena : graph.Graph)
  (v : alloc.vec.Vec scope.Level) (v1 : alloc.vec.Vec graph.Instance)
  (i : Std.Usize) (i1 : Std.Usize) (v2 : alloc.vec.Vec graph.Instance)
  (v3 : alloc.vec.Vec Bool) (v4 : alloc.vec.Vec (Option scope.Occurrence))
  (i2 : scope.Index graph.Member) (i3 : scope.Index scope.Binding)
  (i4 : scope.Index scope.Binding) (i5 : scope.Index Unit)
  (v5 : alloc.vec.Vec Bool) (v6 : alloc.vec.Vec Bool)
  (clause : exposure.clause.Clause) :
  Result exposure.clause.Clause
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok clause
  | some id =>
    let l ←
      scope.Scopes.level
        {
          levels := v,
          order := v1,
          earlier := i,
          start := i1,
          regions := v2,
          unused := v3,
          sites := v4,
          properties := i2,
          captures := i3,
          inferred := i4,
          excluded := i5,
          indexed := v5,
          module_reads := v6
        } id
    if l.region != 0#usize
    then
      let clause1 ←
        exposure.clause.Clause.declare clause arena
          {
            levels := v,
            order := v1,
            earlier := i,
            start := i1,
            regions := v2,
            unused := v3,
            sites := v4,
            properties := i2,
            captures := i3,
            inferred := i4,
            excluded := i5,
            indexed := v5,
            module_reads := v6
          } id
      exposure.clause.read_loop0 iter1 arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5
        v6 clause1
    else
      exposure.clause.read_loop0 iter1 arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5
        v6 clause
partial_fixpoint

@[rust_loop]
def exposure.clause.read_loop1
  (iter : core.slice.iter.Iter graph.Instance) (arena : graph.Graph)
  (v : alloc.vec.Vec scope.Level) (v1 : alloc.vec.Vec graph.Instance)
  (i : Std.Usize) (i1 : Std.Usize) (v2 : alloc.vec.Vec graph.Instance)
  (v3 : alloc.vec.Vec Bool) (v4 : alloc.vec.Vec (Option scope.Occurrence))
  (i2 : scope.Index graph.Member) (i3 : scope.Index scope.Binding)
  (i4 : scope.Index scope.Binding) (i5 : scope.Index Unit)
  (v5 : alloc.vec.Vec Bool) (v6 : alloc.vec.Vec Bool) (f : structure.Facts)
  (m : overlay.Map) (access : exposure.Exposure)
  (clause : exposure.clause.Clause) :
  Result exposure.clause.Clause
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok clause
  | some id =>
    let o1 ← exposure.clause.Clause.opened clause id
    match o1 with
    | none =>
      exposure.clause.read_loop1 iter1 arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5
        v6 f m access clause
    | some targets =>
      let clause1 ←
        exposure.clause.Clause.opens clause arena
          {
            scopes :=
              {
                levels := v,
                order := v1,
                earlier := i,
                start := i1,
                regions := v2,
                unused := v3,
                sites := v4,
                properties := i2,
                captures := i3,
                inferred := i4,
                excluded := i5,
                indexed := v5,
                module_reads := v6
              },
            facts := f,
            map := m
          } access id targets
      exposure.clause.read_loop1 iter1 arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5
        v6 f m access clause1
partial_fixpoint

@[rust_loop]
def exposure.clause.read_loop2
  (iter : core.slice.iter.Iter graph.Instance) (arena : graph.Graph)
  (v : alloc.vec.Vec scope.Level) (v1 : alloc.vec.Vec graph.Instance)
  (i : Std.Usize) (i1 : Std.Usize) (v2 : alloc.vec.Vec graph.Instance)
  (v3 : alloc.vec.Vec Bool) (v4 : alloc.vec.Vec (Option scope.Occurrence))
  (i2 : scope.Index graph.Member) (i3 : scope.Index scope.Binding)
  (i4 : scope.Index scope.Binding) (i5 : scope.Index Unit)
  (v5 : alloc.vec.Vec Bool) (v6 : alloc.vec.Vec Bool) (f : structure.Facts)
  (m : overlay.Map) (choices : signature.Selection)
  (clause : exposure.clause.Clause) :
  Result exposure.clause.Clause
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok clause
  | some id =>
    let l ←
      scope.Scopes.level
        {
          levels := v,
          order := v1,
          earlier := i,
          start := i1,
          regions := v2,
          unused := v3,
          sites := v4,
          properties := i2,
          captures := i3,
          inferred := i4,
          excluded := i5,
          indexed := v5,
          module_reads := v6
        } id
    if l.region != 0#usize
    then
      let b ← signature.Selection.refused choices l.region
      let clause1 ←
        exposure.clause.Clause.body clause arena
          {
            scopes :=
              {
                levels := v,
                order := v1,
                earlier := i,
                start := i1,
                regions := v2,
                unused := v3,
                sites := v4,
                properties := i2,
                captures := i3,
                inferred := i4,
                excluded := i5,
                indexed := v5,
                module_reads := v6
              },
            facts := f,
            map := m
          } id b
      let clause2 ←
        exposure.clause.Clause.lose clause1 arena
          {
            scopes :=
              {
                levels := v,
                order := v1,
                earlier := i,
                start := i1,
                regions := v2,
                unused := v3,
                sites := v4,
                properties := i2,
                captures := i3,
                inferred := i4,
                excluded := i5,
                indexed := v5,
                module_reads := v6
              },
            facts := f,
            map := m
          } id
      exposure.clause.read_loop2 iter1 arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5
        v6 f m choices clause2
    else
      exposure.clause.read_loop2 iter1 arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5
        v6 f m choices clause
partial_fixpoint

def exposure.clause.read
  (arena : graph.Graph) (around : signature.roles.References)
  (access : exposure.Exposure) (choices : signature.Selection)
  (clock : budget.Meter) :
  Result exposure.clause.Reads
  := do
  let i ← scope.Index.new exposure.clause.Piece
  let i1 ← scope.Index.new exposure.clause.Part
  let i2 ← scope.Index.new Unit
  let p ← walk.Pending.new exposure.clause.Part
  let r ← exposure.clause.Reads.none
  let m ← budget.Meter.apart clock
  let c ← exposure.crossing.Crossings.new r 0#usize m
  let s := alloc.vec.Vec.deref around.scopes.order
  let iter ← core.slice.Slice.iter s
  let clause ←
    exposure.clause.read_loop0 iter arena around.scopes.levels
      around.scopes.order around.scopes.earlier around.scopes.start
      around.scopes.regions around.scopes.unused around.scopes.sites
      around.scopes.properties around.scopes.captures around.scopes.inferred
      around.scopes.excluded around.scopes.indexed around.scopes.module_reads
      {
        changes := (alloc.vec.Vec.new Bool),
        readers := (alloc.vec.Vec.new (alloc.vec.Vec exposure.clause.Part)),
        pieces := i,
        targets := i,
        lists := i1,
        provided := i2,
        modules := i2,
        inside := i2,
        under := i2,
        seen := i2,
        work := p,
        paths := c
      }
  let s1 := alloc.vec.Vec.deref around.scopes.order
  let iter1 ← core.slice.Slice.iter s1
  let clause1 ←
    exposure.clause.read_loop1 iter1 arena around.scopes.levels
      around.scopes.order around.scopes.earlier around.scopes.start
      around.scopes.regions around.scopes.unused around.scopes.sites
      around.scopes.properties around.scopes.captures around.scopes.inferred
      around.scopes.excluded around.scopes.indexed around.scopes.module_reads
      around.facts around.map access clause
  let s2 := alloc.vec.Vec.deref around.scopes.order
  let iter2 ← core.slice.Slice.iter s2
  let clause2 ←
    exposure.clause.read_loop2 iter2 arena around.scopes.levels
      around.scopes.order around.scopes.earlier around.scopes.start
      around.scopes.regions around.scopes.unused around.scopes.sites
      around.scopes.properties around.scopes.captures around.scopes.inferred
      around.scopes.excluded around.scopes.indexed around.scopes.module_reads
      around.facts around.map choices clause1
  let clause3 ← exposure.clause.Clause.propagate clause2
  let b := core.option.Option.is_none clause3.paths.clock.failure
  ok { changes := clause3.changes, pieces := clause3.pieces, complete := b }

@[rust_loop]
def exposure.checks.Exposure.check_loop
  (b : Bool) (v : alloc.vec.Vec (alloc.vec.Vec exposure.Requirement))
  (v1 : alloc.vec.Vec Bool) (o : Option exposure.rows.RowInputs)
  (l : exposure.levels.Levels)
  (v2 : alloc.vec.Vec (Option exposure.published.Needs)) (arena : graph.Graph)
  (v3 : alloc.vec.Vec scope.Level) (v4 : alloc.vec.Vec graph.Instance)
  (i : Std.Usize) (i1 : Std.Usize) (v5 : alloc.vec.Vec graph.Instance)
  (v6 : alloc.vec.Vec Bool) (v7 : alloc.vec.Vec (Option scope.Occurrence))
  (i2 : scope.Index graph.Member) (i3 : scope.Index scope.Binding)
  (i4 : scope.Index scope.Binding) (i5 : scope.Index Unit)
  (v8 : alloc.vec.Vec Bool) (v9 : alloc.vec.Vec Bool) (f : structure.Facts)
  (m : overlay.Map) (cursor : exposure.checks.Walk) :
  Result ((alloc.vec.Vec exposure.checks.Denied) ×
    exposure.crossing.Crossings)
  := do
  let (o1, p) ← walk.Pending.pop cursor.work
  match o1 with
  | none => ok (cursor.denied, cursor.paths)
  | some task =>
    let (b1, m1) ← budget.Meter.spend cursor.paths.clock 1#usize
    if b1
    then
      let cursor1 ←
        exposure.checks.Walk.step
          { cursor with work := p, paths := { cursor.paths with clock := m1 } }
          arena
          {
            scopes :=
              {
                levels := v3,
                order := v4,
                earlier := i,
                start := i1,
                regions := v5,
                unused := v6,
                sites := v7,
                properties := i2,
                captures := i3,
                inferred := i4,
                excluded := i5,
                indexed := v8,
                module_reads := v9
              },
            facts := f,
            map := m
          }
          {
            complete := b,
            members := v,
            provisional := v1,
            rows := o,
            levels := l,
            solved := v2
          } task
      exposure.checks.Exposure.check_loop b v v1 o l v2 arena v3 v4 i i1 v5 v6
        v7 i2 i3 i4 i5 v8 v9 f m cursor1
    else ok (cursor.denied, { cursor.paths with clock := m1 })
partial_fixpoint

def exposure.checks.Exposure.check
  (self : exposure.Exposure) (arena : graph.Graph)
  (around : signature.roles.References) (choices : signature.Selection)
  (root : graph.Instance) (clock : budget.Meter) :
  Result ((alloc.vec.Vec exposure.checks.Denied) × budget.Meter)
  := do
  let b ← alloc.vec.Vec.is_empty around.scopes.regions
  let reads ←
    if b
    then exposure.clause.Reads.none
    else exposure.clause.read arena around self choices clock
  let i ← exposure.levels.Levels.height self.levels around.scopes
  let limit ← lift (core.num.Usize.saturating_add i 1#usize)
  let p ← walk.Pending.new exposure.checks.Task
  let i1 ← scope.Index.new Unit
  let i2 ← exposure.checks.targets around.scopes around.facts
  let c ← exposure.crossing.Crossings.new reads limit clock
  let p1 ← walk.Pending.push p (exposure.checks.Task.Body root)
  let (v, c1) ←
    exposure.checks.Exposure.check_loop self.complete self.members
      self.provisional self.rows self.levels self.solved arena
      around.scopes.levels around.scopes.order around.scopes.earlier
      around.scopes.start around.scopes.regions around.scopes.unused
      around.scopes.sites around.scopes.properties around.scopes.captures
      around.scopes.inferred around.scopes.excluded around.scopes.indexed
      around.scopes.module_reads around.facts around.map
      {
        work := p1,
        bodies := i1,
        nodes := i1,
        bundles := i1,
        targets := i2,
        denied := (alloc.vec.Vec.new exposure.checks.Denied),
        paths := c
      }
  ok (v, c1.clock)

def exposure.Flow.edge
  (self : exposure.Flow) («from» : exposure.Slot) (reader : exposure.Slot) :
  Result exposure.Flow
  := do
  let (b, m) ← budget.Meter.spend self.clock 1#usize
  if b
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sets)
    let (o, get_mut_back) ←
      core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
        exposure.Set) s «from»
    match o with
    | none =>
      let s1 := get_mut_back none
      let v := deref_mut_back s1
      ok { self with sets := v, clock := m }
    | some v =>
      let v1 ← alloc.vec.Vec.push v.readers reader
      let s1 := get_mut_back (some { v with readers := v1 })
      let v2 := deref_mut_back s1
      ok { self with sets := v2, clock := m }
  else ok { self with clock := m }

def exposure.collect.Flow.bundle
  (self : exposure.Flow) (arena : graph.Graph) (site : graph.Instance)
  (reader : exposure.Slot) (rows : graph.Rows)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let items ← graph.Graph.bundle_items arena rows
  let b ← core.slice.Slice.is_empty items
  if b
  then ok (self, work)
  else
    let o ← scope.Index.get self.bundles site rows
    match o with
    | none =>
      let i := Slice.len items
      let (b1, m) ← budget.Meter.spend self.clock i
      if b1
      then
        let («from», self1) ←
          exposure.Flow.slot { self with clock := m } (exposure.Filter.At site)
        let (_, i1) ← scope.Index.insert self1.bundles site rows «from»
        let self2 ←
          exposure.Flow.edge { self1 with bundles := i1 } «from» reader
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            items
        let work1 ← exposure.collect.Flow.bundle_loop iter work «from»
        ok (self2, work1)
      else ok ({ self with clock := m }, work)
    | some known =>
      let (b1, i) ← scope.Index.insert self.joined known reader ()
      if b1
      then
        let self1 ← exposure.Flow.edge { self with joined := i } known reader
        ok (self1, work)
      else ok ({ self with joined := i }, work)

@[rust_loop]
def exposure.collect.Flow.descend_loop0
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (n : graph.Number)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena (graph.Term.Number n) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop0 i1 { self with clock := m } arena
        reader n work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop1
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (n : graph.Name) (b : Bool)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena (graph.Term.Text n b) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b1, m) ← budget.Meter.spend self.clock 1#usize
    if b1
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop1 i1 { self with clock := m } arena
        reader n b work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop2
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (b : Bool)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena (graph.Term.Boolean b) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b1, m) ← budget.Meter.spend self.clock 1#usize
    if b1
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop2 i1 { self with clock := m } arena
        reader b work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop3
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (work : walk.Pending (graph.Node × exposure.Slot))
  :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena graph.Term.Empty i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop3 i1 { self with clock := m } arena
        reader work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop4
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (n : graph.Name)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena (graph.Term.Read n) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop4 i1 { self with clock := m } arena
        reader n work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop5
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (n : graph.Name)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena (graph.Term.Parameter n) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop5 i1 { self with clock := m } arena
        reader n work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop6
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (work : walk.Pending (graph.Node × exposure.Slot))
  :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena graph.Term.Hole i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop6 i1 { self with clock := m } arena
        reader work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop7
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (n : graph.Node) (i1 : Std.Usize) (i2 : Std.Usize)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena (graph.Term.Grace n i1 i2) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i3 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop7 i3 { self with clock := m } arena
        reader n i1 i2 work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop8
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (n : graph.Node) (n1 : graph.Name)
  (o : Option graph.Site) (o1 : Option graph.Rows) (n2 : graph.Node)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o2 ← walk.child arena (graph.Term.Dot n n1 o o1 n2) i
  match o2 with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop8 i1 { self with clock := m } arena
        reader n n1 o o1 n2 work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop9
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (n : graph.Node) (o : Option graph.Site)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o1 ← walk.child arena (graph.Term.Spread n o) i
  match o1 with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop9 i1 { self with clock := m } arena
        reader n o work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop10
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (k : lexer.Kind) (n : graph.Node)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena (graph.Term.Unary k n) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop10 i1 { self with clock := m } arena
        reader k n work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop11
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (k : lexer.Kind) (n : graph.Node) (n1 : graph.Node)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena (graph.Term.Binary k n n1) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop11 i1 { self with clock := m } arena
        reader k n n1 work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.descend_loop12
  (i : Std.Usize) (self : exposure.Flow) (arena : graph.Graph)
  (reader : exposure.Slot) (n : graph.Node) (c : graph.Chain)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  let o ← walk.child arena (graph.Term.Comparison n c) i
  match o with
  | none => ok (self, work)
  | some p =>
    let (node, _) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let work1 ← walk.Pending.push work (node, reader)
      let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
      exposure.collect.Flow.descend_loop12 i1 { self with clock := m } arena
        reader n c work1
    else ok ({ self with clock := m }, work)
partial_fixpoint

def exposure.collect.Flow.descend
  (self : exposure.Flow) (arena : graph.Graph) (site : graph.Instance)
  (reader : exposure.Slot) (term : graph.Term)
  (work : walk.Pending (graph.Node × exposure.Slot)) :
  Result (exposure.Flow × (walk.Pending (graph.Node × exposure.Slot)))
  := do
  match term with
  | graph.Term.Number n =>
    exposure.collect.Flow.descend_loop0 0#usize self arena reader n work
  | graph.Term.Text n b =>
    exposure.collect.Flow.descend_loop1 0#usize self arena reader n b work
  | graph.Term.Boolean b =>
    exposure.collect.Flow.descend_loop2 0#usize self arena reader b work
  | graph.Term.Empty =>
    exposure.collect.Flow.descend_loop3 0#usize self arena reader work
  | graph.Term.Read n =>
    exposure.collect.Flow.descend_loop4 0#usize self arena reader n work
  | graph.Term.Parameter n =>
    exposure.collect.Flow.descend_loop5 0#usize self arena reader n work
  | graph.Term.Hole =>
    exposure.collect.Flow.descend_loop6 0#usize self arena reader work
  | graph.Term.Grace n i i1 =>
    exposure.collect.Flow.descend_loop7 0#usize self arena reader n i i1 work
  | graph.Term.Block id =>
    let self1 ← exposure.Flow.edge self id reader
    ok (self1, work)
  | graph.Term.Capture rows =>
    exposure.collect.Flow.bundle self arena site reader rows work
  | graph.Term.List rows =>
    exposure.collect.Flow.bundle self arena site reader rows work
  | graph.Term.Call n rows =>
    let work1 ← walk.Pending.push work (n, reader)
    exposure.collect.Flow.bundle self arena site reader rows work1
  | graph.Term.Dot n n1 o o1 n2 =>
    exposure.collect.Flow.descend_loop8 0#usize self arena reader n n1 o o1 n2
      work
  | graph.Term.Select n rows =>
    let work1 ← walk.Pending.push work (n, reader)
    exposure.collect.Flow.bundle self arena site reader rows work1
  | graph.Term.Spread n o =>
    exposure.collect.Flow.descend_loop9 0#usize self arena reader n o work
  | graph.Term.Unary k n =>
    exposure.collect.Flow.descend_loop10 0#usize self arena reader k n work
  | graph.Term.Binary k n n1 =>
    exposure.collect.Flow.descend_loop11 0#usize self arena reader k n n1 work
  | graph.Term.Comparison n c =>
    exposure.collect.Flow.descend_loop12 0#usize self arena reader n c work

def exposure.Flow.read
  (self : exposure.Flow) (arena : graph.Graph) (m : graph.Member)
  (reader : exposure.Slot) :
  Result exposure.Flow
  := do
  let p ← graph.Graph.property arena m
  let i := p.body
  exposure.Flow.edge self i reader

def exposure.paths.Flow.crossing
  (self : exposure.Flow) (arena : graph.Graph) (id : graph.Instance)
  (reader : exposure.Slot) (mode : exposure.paths.Trail) :
  Result exposure.Flow
  := do
  let a ← graph.Graph.body arena id
  let b ←
    match a.kind with
    | graph.Definition.Inferred => ok false
    | graph.Definition.Written => ok false
    | graph.Definition.Branch => ok false
    | graph.Definition.Family => ok false
    | graph.Definition.Alias _ b1 _ => if b1
                                       then ok true
                                       else ok false
    | graph.Definition.Native _ => ok false
  if b
  then
    let view ← exposure.Flow.place self id
    let b1 ←
      match mode with
      | exposure.paths.Trail.Value => ok true
      | exposure.paths.Trail.Through => ok true
      | exposure.paths.Trail.Reference => ok false
      | exposure.paths.Trail.Open => ok false
    let «from» ← if b1
                     then ok view.crossed
                     else ok view.opened
    exposure.Flow.edge self «from» reader
  else ok self

@[rust_loop]
def exposure.paths.Flow.opened_name_loop
  (current : Option graph.Instance) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (reader : exposure.Slot)
  (through : graph.Instance) (m : graph.Member) :
  Result exposure.Flow
  := do
  match current with
  | none => exposure.Flow.read self arena m reader
  | some id =>
    let (b, m1) ← budget.Meter.read self.clock 1#usize
    if b
    then
      let a ← graph.Graph.body arena id
      let s ← graph.Graph.bundle_items arena a.opens
      let b1 ← core.slice.Slice.is_empty s
      let self1 ←
        if b1
        then ok { self with clock := m1 }
        else
          do
          let p ← exposure.Flow.place { self with clock := m1 } id
          exposure.Flow.edge { self with clock := m1 } p.consult reader
      if id = through
      then exposure.Flow.read self1 arena m reader
      else
        let l ← scope.Scopes.level scopes id
        exposure.paths.Flow.opened_name_loop l.parent self1 arena scopes reader
          through m
    else ok { self with clock := m1 }
partial_fixpoint

def exposure.paths.Flow.opened_name
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (site : graph.Instance) (reader : exposure.Slot)
  (selected : structure.Resolution) :
  Result exposure.Flow
  := do
  match selected with
  | structure.Resolution.Unused => ok self
  | structure.Resolution.Pending => ok self
  | structure.Resolution.Present => ok self
  | structure.Resolution.Missing => ok self
  | structure.Resolution.Parameter _ => ok self
  | structure.Resolution.Direct _ => ok self
  | structure.Resolution.Opened through m =>
    exposure.paths.Flow.opened_name_loop (some site) self arena scopes reader
      through m
  | structure.Resolution.Ambiguous _ => ok self

@[rust_loop]
def exposure.paths.Flow.trail_loop0
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map) (site : graph.Instance)
  (reader : exposure.Slot) (mode : exposure.paths.Trail) (cursor : graph.Node)
  (cross : Bool) :
  Result exposure.Flow
  := do
  let e ← graph.Graph.expr arena cursor
  match e.term with
  | graph.Term.Number _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Text _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Boolean _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Empty =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Read _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Parameter _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Hole =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Grace _ _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Block _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Capture _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.List _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Call _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Dot receiver _ _ _ _ =>
    let (b, m) ← budget.Meter.read self.clock 1#usize
    if b
    then
      let o ← exposure.paths.step arena scopes facts map cursor mode
      match o with
      | none =>
        exposure.paths.Flow.trail_loop0 { self with clock := m } arena scopes
          facts map site reader mode receiver true
      | some m1 =>
        let self1 ←
          exposure.Flow.read { self with clock := m } arena m1 reader
        if cross
        then
          let p ← graph.Graph.property arena m1
          let self2 ←
            exposure.paths.Flow.crossing self1 arena p.body reader mode
          exposure.paths.Flow.trail_loop0 self2 arena scopes facts map site
            reader mode receiver true
        else
          exposure.paths.Flow.trail_loop0 self1 arena scopes facts map site
            reader mode receiver true
    else ok { self with clock := m }
  | graph.Term.Select _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Spread _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Unary _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Binary _ _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Comparison _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
partial_fixpoint

@[rust_loop]
def exposure.paths.Flow.trail_loop1
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map) (site : graph.Instance)
  (reader : exposure.Slot) (mode : exposure.paths.Trail) (cursor : graph.Node)
  (cross : Bool) :
  Result exposure.Flow
  := do
  let e ← graph.Graph.expr arena cursor
  match e.term with
  | graph.Term.Number _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Text _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Boolean _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Empty =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Read _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Parameter _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Hole =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Grace _ _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Block _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Capture _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.List _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Call _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Dot receiver _ _ _ _ =>
    let (b, m) ← budget.Meter.read self.clock 1#usize
    if b
    then
      let o ← exposure.paths.step arena scopes facts map cursor mode
      match o with
      | none =>
        exposure.paths.Flow.trail_loop1 { self with clock := m } arena scopes
          facts map site reader mode receiver true
      | some m1 =>
        let self1 ←
          exposure.Flow.read { self with clock := m } arena m1 reader
        if cross
        then
          let p ← graph.Graph.property arena m1
          let self2 ←
            exposure.paths.Flow.crossing self1 arena p.body reader mode
          exposure.paths.Flow.trail_loop1 self2 arena scopes facts map site
            reader mode receiver true
        else
          exposure.paths.Flow.trail_loop1 self1 arena scopes facts map site
            reader mode receiver true
    else ok { self with clock := m }
  | graph.Term.Select _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Spread _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Unary _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Binary _ _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
  | graph.Term.Comparison _ _ =>
    match e.term with
    | graph.Term.Number _ => ok self
    | graph.Term.Text _ _ => ok self
    | graph.Term.Boolean _ => ok self
    | graph.Term.Empty => ok self
    | graph.Term.Read _ =>
      let selected ← exposure.paths.selection facts map cursor
      let b ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok true
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      let self1 ←
        if b
        then
          exposure.paths.Flow.opened_name self arena scopes site reader
            selected
        else ok self
      let o ← structure.Resolution.member selected
      match o with
      | none => ok self1
      | some m =>
        if cross
        then
          let p ← graph.Graph.property arena m
          exposure.paths.Flow.crossing self1 arena p.body reader mode
        else ok self1
    | graph.Term.Parameter _ => ok self
    | graph.Term.Hole => ok self
    | graph.Term.Grace _ _ _ => ok self
    | graph.Term.Block id =>
      exposure.paths.Flow.crossing self arena id reader mode
    | graph.Term.Capture _ => ok self
    | graph.Term.List _ => ok self
    | graph.Term.Call _ _ => ok self
    | graph.Term.Dot _ _ _ _ _ => ok self
    | graph.Term.Select _ _ => ok self
    | graph.Term.Spread _ _ => ok self
    | graph.Term.Unary _ _ => ok self
    | graph.Term.Binary _ _ _ => ok self
    | graph.Term.Comparison _ _ => ok self
partial_fixpoint

def exposure.paths.Flow.trail
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map) (site : graph.Instance)
  (reader : exposure.Slot) (n : graph.Node) (mode : exposure.paths.Trail) :
  Result exposure.Flow
  := do
  let b ←
    match mode with
    | exposure.paths.Trail.Value => ok false
    | exposure.paths.Trail.Through => ok true
    | exposure.paths.Trail.Reference => ok false
    | exposure.paths.Trail.Open => ok false
  if b
  then
    let b1 ← exposure.paths.repeated_terminal arena scopes facts map site n
    if b1
    then exposure.Flow.edge self site reader
    else
      let b2 ←
        match mode with
        | exposure.paths.Trail.Value => ok true
        | exposure.paths.Trail.Through => ok false
        | exposure.paths.Trail.Reference => ok false
        | exposure.paths.Trail.Open => ok false
      exposure.paths.Flow.trail_loop0 self arena scopes facts map site reader
        mode n (¬ b2)
  else
    let b1 ←
      match mode with
      | exposure.paths.Trail.Value => ok true
      | exposure.paths.Trail.Through => ok false
      | exposure.paths.Trail.Reference => ok false
      | exposure.paths.Trail.Open => ok false
    exposure.paths.Flow.trail_loop1 self arena scopes facts map site reader
      mode n (¬ b1)

def exposure.paths.Flow.path
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map)
  («at» : (graph.Instance × exposure.Slot)) (n : graph.Node) :
  Result exposure.Flow
  := do
  let (i, s) := «at»
  exposure.paths.Flow.trail self arena scopes facts map i s n
    exposure.paths.Trail.Value

@[rust_loop]
def exposure.collect.Flow.expression_loop
  (work : walk.Pending (graph.Node × exposure.Slot)) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (site : graph.Instance) :
  Result exposure.Flow
  := do
  let (o, work1) ← walk.Pending.pop work
  match o with
  | none => ok self
  | some p =>
    let (node, reader) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let e ← graph.Graph.expr arena node
      match e.term with
      | graph.Term.Number _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Text _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Boolean _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Empty =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader graph.Term.Empty work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Read _ =>
        let selected ← exposure.paths.selection facts map node
        match selected with
        | structure.Resolution.Unused =>
          let self1 ←
            exposure.paths.Flow.opened_name { self with clock := m } arena
              scopes site reader structure.Resolution.Unused
          exposure.collect.Flow.expression_loop work1 self1 arena scopes facts
            map site
        | structure.Resolution.Pending =>
          let self1 ←
            exposure.paths.Flow.opened_name { self with clock := m } arena
              scopes site reader structure.Resolution.Pending
          exposure.collect.Flow.expression_loop work1 self1 arena scopes facts
            map site
        | structure.Resolution.Present =>
          let self1 ←
            exposure.paths.Flow.opened_name { self with clock := m } arena
              scopes site reader structure.Resolution.Present
          exposure.collect.Flow.expression_loop work1 self1 arena scopes facts
            map site
        | structure.Resolution.Missing =>
          let self1 ←
            exposure.paths.Flow.opened_name { self with clock := m } arena
              scopes site reader structure.Resolution.Missing
          exposure.collect.Flow.expression_loop work1 self1 arena scopes facts
            map site
        | structure.Resolution.Parameter _ =>
          let self1 ←
            exposure.paths.Flow.opened_name { self with clock := m } arena
              scopes site reader selected
          exposure.collect.Flow.expression_loop work1 self1 arena scopes facts
            map site
        | structure.Resolution.Direct m1 =>
          let self1 ←
            exposure.Flow.read { self with clock := m } arena m1 reader
          exposure.collect.Flow.expression_loop work1 self1 arena scopes facts
            map site
        | structure.Resolution.Opened _ _ =>
          let self1 ←
            exposure.paths.Flow.opened_name { self with clock := m } arena
              scopes site reader selected
          exposure.collect.Flow.expression_loop work1 self1 arena scopes facts
            map site
        | structure.Resolution.Ambiguous _ =>
          let self1 ←
            exposure.paths.Flow.opened_name { self with clock := m } arena
              scopes site reader selected
          exposure.collect.Flow.expression_loop work1 self1 arena scopes facts
            map site
      | graph.Term.Parameter «name» =>
        let self1 ←
          exposure.collect.Flow.parameter { self with clock := m } arena scopes
            site reader «name»
        exposure.collect.Flow.expression_loop work1 self1 arena scopes facts
          map site
      | graph.Term.Hole =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader graph.Term.Hole work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Grace _ _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Block _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Capture _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.List _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Call _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Dot receiver _ _ arguments fallback =>
        let p1 ← overlay.Map.at map node
        let b1 ←
          match p1.route with
          | structure.Route.Pending => ok false
          | structure.Route.Declared _ => ok true
          | structure.Route.BranchOnly _ => ok false
          | structure.Route.Failure => ok false
          | structure.Route.Intrinsic _ _ => ok false
          | structure.Route.Extension _ => ok false
        let (self1, work2) ←
          if b1
          then
            do
            let self2 ←
              exposure.paths.Flow.path { self with clock := m } arena scopes
                facts map (site, reader) node
            ok (self2, work1)
          else
            do
            let work3 ← walk.Pending.push work1 (receiver, reader)
            let b2 ← exposure.collect.reads_fallback p1.route
            let p2 ←
              if b2
              then walk.Pending.push work3 (fallback, reader)
              else ok work3
            ok ({ self with clock := m }, p2)
        match arguments with
        | none =>
          exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
            map site
        | some args =>
          let (self2, work3) ←
            exposure.collect.Flow.bundle self1 arena site reader args work2
          exposure.collect.Flow.expression_loop work3 self2 arena scopes facts
            map site
      | graph.Term.Select _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Spread _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Unary _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Binary _ _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
      | graph.Term.Comparison _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena site
            reader e.term work1
        exposure.collect.Flow.expression_loop work2 self1 arena scopes facts
          map site
    else ok { self with clock := m }
partial_fixpoint

def exposure.collect.Flow.expression
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map)
  («at» : (graph.Instance × exposure.Slot)) (n : graph.Node) :
  Result exposure.Flow
  := do
  let (site, initial) := «at»
  let work ← walk.Pending.new (graph.Node × exposure.Slot)
  let work1 ← walk.Pending.push work (n, initial)
  exposure.collect.Flow.expression_loop work1 self arena scopes facts map site

def exposure.refused.Flow.value
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  («at» : (graph.Instance × exposure.Slot)) («name» : graph.Name)
  (found : structure.Resolution) :
  Result exposure.Flow
  := do
  let (site, reader) := «at»
  match found with
  | structure.Resolution.Unused =>
    exposure.paths.Flow.opened_name self arena scopes site reader
      structure.Resolution.Unused
  | structure.Resolution.Pending =>
    exposure.paths.Flow.opened_name self arena scopes site reader
      structure.Resolution.Pending
  | structure.Resolution.Present =>
    exposure.paths.Flow.opened_name self arena scopes site reader
      structure.Resolution.Present
  | structure.Resolution.Missing =>
    exposure.paths.Flow.opened_name self arena scopes site reader
      structure.Resolution.Missing
  | structure.Resolution.Parameter owner =>
    exposure.settle.Flow.include self reader { «name», owner }
  | structure.Resolution.Direct m => exposure.Flow.read self arena m reader
  | structure.Resolution.Opened _ _ =>
    exposure.paths.Flow.opened_name self arena scopes site reader found
  | structure.Resolution.Ambiguous _ =>
    exposure.paths.Flow.opened_name self arena scopes site reader found

def exposure.refused.Flow.name
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) («at» : (graph.Instance × exposure.Slot))
  («name» : graph.Name) :
  Result exposure.Flow
  := do
  let (i, _) := «at»
  let (found, m) ←
    structure.queries.Facts.finished facts arena scopes i «name» self.clock
  exposure.refused.Flow.value { self with clock := m } arena scopes «at»
    «name» found

def exposure.refused.Flow.written
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) («at» : (graph.Instance × exposure.Slot))
  («name» : graph.Name) :
  Result exposure.Flow
  := do
  let (i, s) := «at»
  let o ← scope.Scopes.member scopes i «name»
  match o with
  | none => exposure.refused.Flow.name self arena scopes facts «at» «name»
  | some m => exposure.Flow.read self arena m s

@[rust_loop]
def exposure.refused.Flow.steps_loop
  (steps : walk.Pending graph.Name) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  («at» : (graph.Instance × exposure.Slot)) (block : Bool)
  (place : structure.Namespace) (last : Option graph.Member) (navigated : Bool)
  :
  Result (exposure.Flow × (graph.Instance × exposure.Slot) × Bool)
  := do
  let (o, steps1) ← walk.Pending.pop steps
  match o with
  | none => ok (self, «at», navigated)
  | some step =>
    let route ← structure.queries.Facts.dot facts scopes place step
    let (self1, at1, last1, navigated1, route1) ←
      if block
      then ok (self, «at», last, navigated, route)
      else
        do
        let (f, p, o1, b) ←
          match route with
          | structure.Route.Pending => ok (self, «at», last, navigated)
          | structure.Route.Declared m =>
            do
            let (self2, (i, s)) ←
              match last with
              | none => ok (self, «at»)
              | some through =>
                do
                let p1 ← graph.Graph.property arena through
                let (_, s1) := «at»
                let self3 ←
                  exposure.paths.Flow.crossing self arena p1.body s1
                    exposure.paths.Trail.Value
                ok (self3, «at»)
            let self3 ← exposure.Flow.read self2 arena m s
            ok (self3, (i, s), some m, true)
          | structure.Route.BranchOnly _ => ok (self, «at», last, navigated)
          | structure.Route.Failure => ok (self, «at», last, navigated)
          | structure.Route.Intrinsic _ _ => ok (self, «at», last, navigated)
          | structure.Route.Extension _ => ok (self, «at», last, navigated)
        ok (f, p, o1, b, route)
    let o1 ← structure.Facts.intrinsic facts step
    let b := core.option.Option.is_none o1
    let (self2, route2) ←
      if b
      then
        if block
        then
          do
          let b1 ←
            match route1 with
            | structure.Route.Pending => ok false
            | structure.Route.Declared _ => ok false
            | structure.Route.BranchOnly _ => ok false
            | structure.Route.Failure => ok false
            | structure.Route.Intrinsic _ _ => ok false
            | structure.Route.Extension _ => ok true
          let f ←
            if b1
            then
              exposure.refused.Flow.written self1 arena scopes facts at1 step
            else ok self1
          ok (f, route1)
        else
          do
          let self3 ←
            exposure.refused.Flow.written self1 arena scopes facts at1 step
          ok (self3, route1)
      else ok (self1, route1)
    let place1 ← structure.queries.Facts.stepped facts arena route2
    exposure.refused.Flow.steps_loop steps1 self2 arena scopes facts at1 block
      place1 last1 navigated1
partial_fixpoint

def exposure.refused.Flow.steps
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) («at» : (graph.Instance × exposure.Slot))
  (head : graph.Node) (steps : walk.Pending graph.Name) :
  Result exposure.Flow
  := do
  let e ← graph.Graph.expr arena head
  let block ←
    match e.term with
    | graph.Term.Number _ => ok false
    | graph.Term.Text _ _ => ok false
    | graph.Term.Boolean _ => ok false
    | graph.Term.Empty => ok false
    | graph.Term.Read _ => ok false
    | graph.Term.Parameter _ => ok false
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
  let (self1, at1, found, place) ←
    match e.term with
    | graph.Term.Number _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Text _ _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Boolean _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Empty =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Read «name» =>
      do
      let (i, _) := «at»
      let (found1, m) ←
        structure.queries.Facts.finished facts arena scopes i «name»
          self.clock
      let place1 ← structure.queries.Facts.selected facts arena found1
      ok ({ self with clock := m }, «at», found1, place1)
    | graph.Term.Parameter _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Hole =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Grace _ _ _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Block id =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Known
        id)
    | graph.Term.Capture _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.List _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Call _ _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Dot _ _ _ _ _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Select _ _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Spread _ _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Unary _ _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Binary _ _ _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
    | graph.Term.Comparison _ _ =>
      ok (self, «at», structure.Resolution.Unused, structure.Namespace.Value)
  let last ← structure.Resolution.member found
  let (self2, at2, navigated) ←
    exposure.refused.Flow.steps_loop steps self1 arena scopes facts at1 block
      place last false
  let e1 ← graph.Graph.expr arena head
  match e1.term with
  | graph.Term.Number _ => ok self2
  | graph.Term.Text _ _ => ok self2
  | graph.Term.Boolean _ => ok self2
  | graph.Term.Empty => ok self2
  | graph.Term.Read «name» =>
    if navigated
    then
      let b ←
        match found with
        | structure.Resolution.Unused => ok false
        | structure.Resolution.Pending => ok false
        | structure.Resolution.Present => ok false
        | structure.Resolution.Missing => ok false
        | structure.Resolution.Parameter _ => ok false
        | structure.Resolution.Direct _ => ok false
        | structure.Resolution.Opened _ _ => ok true
        | structure.Resolution.Ambiguous _ => ok false
      if b
      then exposure.refused.Flow.value self2 arena scopes at2 «name» found
      else ok self2
    else exposure.refused.Flow.value self2 arena scopes at2 «name» found
  | graph.Term.Parameter _ => ok self2
  | graph.Term.Hole => ok self2
  | graph.Term.Grace _ _ _ => ok self2
  | graph.Term.Block _ => ok self2
  | graph.Term.Capture _ => ok self2
  | graph.Term.List _ => ok self2
  | graph.Term.Call _ _ => ok self2
  | graph.Term.Dot _ _ _ _ _ => ok self2
  | graph.Term.Select _ _ => ok self2
  | graph.Term.Spread _ _ => ok self2
  | graph.Term.Unary _ _ => ok self2
  | graph.Term.Binary _ _ _ => ok self2
  | graph.Term.Comparison _ _ => ok self2

@[rust_loop]
def exposure.refused.Flow.refused_loop
  (work : walk.Pending (graph.Node × exposure.Slot)) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (i : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, work1) ← walk.Pending.pop work
  match o with
  | none => ok self
  | some p =>
    let (n, reader) := p
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let e ← graph.Graph.expr arena n
      match e.term with
      | graph.Term.Number _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Text _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Boolean _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Empty =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            graph.Term.Empty work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Read «name» =>
        let self1 ←
          exposure.refused.Flow.written { self with clock := m } arena scopes
            facts (i, reader) «name»
        exposure.refused.Flow.refused_loop work1 self1 arena scopes facts i
      | graph.Term.Parameter «name» =>
        let self1 ←
          exposure.refused.Flow.name { self with clock := m } arena scopes
            facts (i, reader) «name»
        exposure.refused.Flow.refused_loop work1 self1 arena scopes facts i
      | graph.Term.Hole =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            graph.Term.Hole work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Grace _ _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Block _ =>
        exposure.refused.Flow.refused_loop work1 { self with clock := m } arena
          scopes facts i
      | graph.Term.Capture _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.List _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Call _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Dot receiver member _ arguments _ =>
        let (self1, work2) ←
          match arguments with
          | none => ok ({ self with clock := m }, work1)
          | some args =>
            exposure.collect.Flow.bundle { self with clock := m } arena i
              reader args work1
        let (head, steps) ← exposure.refused.split arena receiver member
        let e1 ← graph.Graph.expr arena head
        let b1 ←
          match e1.term with
          | graph.Term.Number _ => ok false
          | graph.Term.Text _ _ => ok false
          | graph.Term.Boolean _ => ok false
          | graph.Term.Empty => ok false
          | graph.Term.Read _ => ok true
          | graph.Term.Parameter _ => ok false
          | graph.Term.Hole => ok false
          | graph.Term.Grace _ _ _ => ok false
          | graph.Term.Block _ => ok false
          | graph.Term.Capture _ => ok false
          | graph.Term.List _ => ok false
          | graph.Term.Call _ _ => ok false
          | graph.Term.Dot _ _ _ _ _ => ok false
          | graph.Term.Select _ _ => ok false
          | graph.Term.Spread _ _ => ok false
          | graph.Term.Unary _ _ => ok false
          | graph.Term.Binary _ _ _ => ok false
          | graph.Term.Comparison _ _ => ok false
        let work3 ←
          if b1
          then ok work2
          else walk.Pending.push work2 (head, reader)
        let self2 ←
          exposure.refused.Flow.steps self1 arena scopes facts (i, reader) head
            steps
        exposure.refused.Flow.refused_loop work3 self2 arena scopes facts i
      | graph.Term.Select _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Spread _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Unary _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Binary _ _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
      | graph.Term.Comparison _ _ =>
        let (self1, work2) ←
          exposure.collect.Flow.descend { self with clock := m } arena i reader
            e.term work1
        exposure.refused.Flow.refused_loop work2 self1 arena scopes facts i
    else ok { self with clock := m }
partial_fixpoint

def exposure.refused.Flow.refuses
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (id : graph.Instance) (target : graph.Node) :
  Result exposure.Flow
  := do
  let work ← walk.Pending.new (graph.Node × exposure.Slot)
  let work1 ← walk.Pending.push work (target, id)
  exposure.refused.Flow.refused_loop work1 self arena scopes facts id

@[rust_loop]
def exposure.paths.Flow.opens_loop0
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (id : graph.Instance) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let head ← exposure.paths.Flow.opens_loop0_loop0 arena n
    let e ← graph.Graph.expr arena head
    let b ←
      match e.term with
      | graph.Term.Number _ => ok false
      | graph.Term.Text _ _ => ok false
      | graph.Term.Boolean _ => ok false
      | graph.Term.Empty => ok false
      | graph.Term.Read _ => ok true
      | graph.Term.Parameter _ => ok false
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
    if b
    then
      let o1 ← overlay.Map.source map head
      match o1 with
      | none =>
        exposure.paths.Flow.opens_loop0 iter1 self arena scopes facts map id
      | some raw =>
        let o2 ← structure.opens.Facts.published_open facts arena scopes raw
        let b1 ←
          match o2 with
          | structure.Open.Pending => ok false
          | structure.Open.Invalid => ok false
          | structure.Open.Parameter _ => ok false
          | structure.Open.Missing _ => ok false
          | structure.Open.Private _ => ok false
          | structure.Open.Provider _ => ok true
        if b1
        then
          let p ← exposure.Flow.place self id
          let self1 ←
            exposure.paths.Flow.trail self arena scopes facts map id
              p.consult n exposure.paths.Trail.Open
          if head != n
          then
            let e1 ← graph.Graph.expr arena head
            let b2 ←
              match e1.term with
              | graph.Term.Number _ => ok false
              | graph.Term.Text _ _ => ok false
              | graph.Term.Boolean _ => ok false
              | graph.Term.Empty => ok false
              | graph.Term.Read _ => ok true
              | graph.Term.Parameter _ => ok false
              | graph.Term.Hole => ok false
              | graph.Term.Grace _ _ _ => ok false
              | graph.Term.Block _ => ok false
              | graph.Term.Capture _ => ok false
              | graph.Term.List _ => ok false
              | graph.Term.Call _ _ => ok false
              | graph.Term.Dot _ _ _ _ _ => ok false
              | graph.Term.Select _ _ => ok false
              | graph.Term.Spread _ _ => ok false
              | graph.Term.Unary _ _ => ok false
              | graph.Term.Binary _ _ _ => ok false
              | graph.Term.Comparison _ _ => ok false
            if b2
            then
              let self2 ←
                exposure.paths.Flow.trail self1 arena scopes facts map id id n
                  exposure.paths.Trail.Open
              exposure.paths.Flow.opens_loop0 iter1 self2 arena scopes facts
                map id
            else
              exposure.paths.Flow.opens_loop0 iter1 self1 arena scopes facts
                map id
          else
            exposure.paths.Flow.opens_loop0 iter1 self1 arena scopes facts map
              id
        else
          exposure.paths.Flow.opens_loop0 iter1 self arena scopes facts map id
    else
      let self1 ← exposure.refused.Flow.refuses self arena scopes facts id n
      exposure.paths.Flow.opens_loop0 iter1 self1 arena scopes facts map id
partial_fixpoint

def exposure.paths.Flow.opens
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map) (id : graph.Instance) :
  Result exposure.Flow
  := do
  let a ← graph.Graph.body arena id
  let s ← graph.Graph.bundle_items arena a.opens
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s
  exposure.paths.Flow.opens_loop0 iter self arena scopes facts map id

def exposure.paths.Flow.reference
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map) (id : graph.Instance)
  (target : graph.Node) :
  Result exposure.Flow
  := do
  let v ← exposure.Flow.place self id
  let self1 ←
    exposure.paths.Flow.trail self arena scopes facts map id v.crossed target
      exposure.paths.Trail.Through
  exposure.paths.Flow.trail self1 arena scopes facts map id v.opened target
    exposure.paths.Trail.Reference

@[rust_loop]
def exposure.collect.Flow.body_loop0
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop0 iter2 self2 arena scopes facts map i root1
      i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop1
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop1 iter2 self2 arena scopes facts map i root1
      i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop2
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop2 iter2 self2 arena scopes facts map i root1
      i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop3
  (iter : core.slice.iter.Iter graph.Arm) (self : exposure.Flow)
  (i : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some arm =>
    let i1 := arm.body
    let self1 ← exposure.Flow.edge self i1 i
    exposure.collect.Flow.body_loop3 iter1 self1 i
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop4
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop4 iter2 self2 arena scopes facts map i root1
      i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop5
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop5 iter2 self2 arena scopes facts map i root1
      i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop6
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop6 iter2 self2 arena scopes facts map i root1
      i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop7
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop7 iter2 self2 arena scopes facts map i root1
      i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop8
  (iter : core.slice.iter.Iter graph.Arm) (self : exposure.Flow)
  (i : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some arm =>
    let i1 := arm.body
    let self1 ← exposure.Flow.edge self i1 i
    exposure.collect.Flow.body_loop8 iter1 self1 i
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop9
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop9 iter2 self2 arena scopes facts map i root1
      i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop10
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop10 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop11
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop11 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop12
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop12 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop13
  (iter : core.slice.iter.Iter graph.Arm) (self : exposure.Flow)
  (i : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some arm =>
    let i1 := arm.body
    let self1 ← exposure.Flow.edge self i1 i
    exposure.collect.Flow.body_loop13 iter1 self1 i
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop14
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop14 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop15
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop15 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop16
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop16 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop17
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop17 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop18
  (iter : core.slice.iter.Iter graph.Arm) (self : exposure.Flow)
  (i : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some arm =>
    let i1 := arm.body
    let self1 ← exposure.Flow.edge self i1 i
    exposure.collect.Flow.body_loop18 iter1 self1 i
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop19
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop19 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop20
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop20 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop21
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop21 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop22
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop22 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop23
  (iter : core.slice.iter.Iter graph.Arm) (self : exposure.Flow)
  (i : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some arm =>
    let i1 := arm.body
    let self1 ← exposure.Flow.edge self i1 i
    exposure.collect.Flow.body_loop23 iter1 self1 i
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop24
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop24 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop25
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop25 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop26
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop26 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop27
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop27 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop28
  (iter : core.slice.iter.Iter graph.Arm) (self : exposure.Flow)
  (i : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some arm =>
    let i1 := arm.body
    let self1 ← exposure.Flow.edge self i1 i
    exposure.collect.Flow.body_loop28 iter1 self1 i
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop29
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop29 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop30
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop30 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop31
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop31 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop32
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop32 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop33
  (iter : core.slice.iter.Iter graph.Arm) (self : exposure.Flow)
  (i : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some arm =>
    let i1 := arm.body
    let self1 ← exposure.Flow.edge self i1 i
    exposure.collect.Flow.body_loop33 iter1 self1 i
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop34
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop34 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop35
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop35 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop36
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop36 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop37
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop37 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop38
  (iter : core.slice.iter.Iter graph.Arm) (self : exposure.Flow)
  (i : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some arm =>
    let i1 := arm.body
    let self1 ← exposure.Flow.edge self i1 i
    exposure.collect.Flow.body_loop38 iter1 self1 i
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.body_loop39
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (i : Std.Usize) (root : Option graph.Instance)
  (i1 : Std.Usize) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let (root1, iter2, b) ←
      match root with
      | none => ok (none, iter1, false)
      | some r =>
        do
        let b1 ← if r = i
                   then ok true
                   else ok false
        ok (some r, iter1, b1)
    let (self1, row) ←
      if b
      then
        do
        let (b1, m) ← budget.Meter.spend self.clock 1#usize
        if b1
        then
          let (slot, self2) ←
            exposure.Flow.slot { self with clock := m } (exposure.Filter.At i)
          let v ← alloc.vec.Vec.push self2.row_slots slot
          let self3 ←
            exposure.Flow.edge { self2 with row_slots := v } slot i1
          ok (self3, slot)
        else ok ({ self with clock := m }, i1)
      else ok (self, i1)
    let self2 ←
      exposure.collect.Flow.expression self1 arena scopes facts map (i, row) n
    exposure.collect.Flow.body_loop39 iter2 self2 arena scopes facts map i
      root1 i1
partial_fixpoint

def exposure.collect.Flow.body
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map) (id : graph.Instance)
  (root : Option graph.Instance) :
  Result exposure.Flow
  := do
  let body ← graph.Graph.body arena id
  let l ← scope.Scopes.level scopes id
  match l.ingress with
  | none =>
    let self1 ← exposure.paths.Flow.opens self arena scopes facts map id
    match body.kind with
    | graph.Definition.Inferred =>
      let s ← graph.Graph.bundle_items arena body.output
      let iter ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          s
      exposure.collect.Flow.body_loop0 iter self1 arena scopes facts map id
        root id
    | graph.Definition.Written =>
      let s ← graph.Graph.bundle_items arena body.output
      let iter ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          s
      exposure.collect.Flow.body_loop1 iter self1 arena scopes facts map id
        root id
    | graph.Definition.Branch =>
      let s ← graph.Graph.bundle_items arena body.output
      let iter ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          s
      exposure.collect.Flow.body_loop2 iter self1 arena scopes facts map id
        root id
    | graph.Definition.Family =>
      let s := alloc.vec.Vec.deref body.arms
      let iter ← core.slice.Slice.iter s
      exposure.collect.Flow.body_loop3 iter self1 id
    | graph.Definition.Alias target reference _ =>
      let self2 ←
        exposure.collect.Flow.expression self1 arena scopes facts map (id, id)
          target
      if reference
      then exposure.paths.Flow.reference self2 arena scopes facts map id target
      else ok self2
    | graph.Definition.Native _ =>
      let s ← graph.Graph.bundle_items arena body.output
      let iter ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          s
      exposure.collect.Flow.body_loop4 iter self1 arena scopes facts map id
        root id
  | some i =>
    match i with
    | scope.Ingress.Prelude =>
      let self1 ← exposure.paths.Flow.opens self arena scopes facts map id
      match body.kind with
      | graph.Definition.Inferred =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop5 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Written =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop6 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Branch =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop7 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Family =>
        let s := alloc.vec.Vec.deref body.arms
        let iter ← core.slice.Slice.iter s
        exposure.collect.Flow.body_loop8 iter self1 id
      | graph.Definition.Alias target reference _ =>
        let self2 ←
          exposure.collect.Flow.expression self1 arena scopes facts map (id,
            id) target
        if reference
        then
          exposure.paths.Flow.reference self2 arena scopes facts map id target
        else ok self2
      | graph.Definition.Native _ =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop9 iter self1 arena scopes facts map id
          root id
    | scope.Ingress.Math =>
      let self1 ← exposure.paths.Flow.opens self arena scopes facts map id
      match body.kind with
      | graph.Definition.Inferred =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop10 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Written =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop11 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Branch =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop12 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Family =>
        let s := alloc.vec.Vec.deref body.arms
        let iter ← core.slice.Slice.iter s
        exposure.collect.Flow.body_loop13 iter self1 id
      | graph.Definition.Alias target reference _ =>
        let self2 ←
          exposure.collect.Flow.expression self1 arena scopes facts map (id,
            id) target
        if reference
        then
          exposure.paths.Flow.reference self2 arena scopes facts map id target
        else ok self2
      | graph.Definition.Native _ =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop14 iter self1 arena scopes facts map id
          root id
    | scope.Ingress.Root =>
      let self1 ← exposure.paths.Flow.opens self arena scopes facts map id
      match body.kind with
      | graph.Definition.Inferred =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop15 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Written =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop16 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Branch =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop17 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Family =>
        let s := alloc.vec.Vec.deref body.arms
        let iter ← core.slice.Slice.iter s
        exposure.collect.Flow.body_loop18 iter self1 id
      | graph.Definition.Alias target reference _ =>
        let self2 ←
          exposure.collect.Flow.expression self1 arena scopes facts map (id,
            id) target
        if reference
        then
          exposure.paths.Flow.reference self2 arena scopes facts map id target
        else ok self2
      | graph.Definition.Native _ =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop19 iter self1 arena scopes facts map id
          root id
    | scope.Ingress.Member m =>
      let recovered ← structure.Facts.recovered_member facts arena m
      if recovered != m
      then
        let self1 ← exposure.Flow.read self arena recovered id
        match body.kind with
        | graph.Definition.Inferred => ok self1
        | graph.Definition.Written => ok self1
        | graph.Definition.Branch => ok self1
        | graph.Definition.Family => ok self1
        | graph.Definition.Alias target b _ =>
          if b
          then
            exposure.paths.Flow.reference self1 arena scopes facts map id
              target
          else ok self1
        | graph.Definition.Native _ => ok self1
      else
        let self1 ← exposure.paths.Flow.opens self arena scopes facts map id
        match body.kind with
        | graph.Definition.Inferred =>
          let s ← graph.Graph.bundle_items arena body.output
          let iter ←
            SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
              s
          exposure.collect.Flow.body_loop20 iter self1 arena scopes facts map
            id root id
        | graph.Definition.Written =>
          let s ← graph.Graph.bundle_items arena body.output
          let iter ←
            SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
              s
          exposure.collect.Flow.body_loop21 iter self1 arena scopes facts map
            id root id
        | graph.Definition.Branch =>
          let s ← graph.Graph.bundle_items arena body.output
          let iter ←
            SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
              s
          exposure.collect.Flow.body_loop22 iter self1 arena scopes facts map
            id root id
        | graph.Definition.Family =>
          let s := alloc.vec.Vec.deref body.arms
          let iter ← core.slice.Slice.iter s
          exposure.collect.Flow.body_loop23 iter self1 id
        | graph.Definition.Alias target reference _ =>
          let self2 ←
            exposure.collect.Flow.expression self1 arena scopes facts map (id,
              id) target
          if reference
          then
            exposure.paths.Flow.reference self2 arena scopes facts map id
              target
          else ok self2
        | graph.Definition.Native _ =>
          let s ← graph.Graph.bundle_items arena body.output
          let iter ←
            SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
              s
          exposure.collect.Flow.body_loop24 iter self1 arena scopes facts map
            id root id
    | scope.Ingress.Arm _ _ =>
      let self1 ← exposure.paths.Flow.opens self arena scopes facts map id
      match body.kind with
      | graph.Definition.Inferred =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop25 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Written =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop26 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Branch =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop27 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Family =>
        let s := alloc.vec.Vec.deref body.arms
        let iter ← core.slice.Slice.iter s
        exposure.collect.Flow.body_loop28 iter self1 id
      | graph.Definition.Alias target reference _ =>
        let self2 ←
          exposure.collect.Flow.expression self1 arena scopes facts map (id,
            id) target
        if reference
        then
          exposure.paths.Flow.reference self2 arena scopes facts map id target
        else ok self2
      | graph.Definition.Native _ =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop29 iter self1 arena scopes facts map id
          root id
    | scope.Ingress.Block _ =>
      let self1 ← exposure.paths.Flow.opens self arena scopes facts map id
      match body.kind with
      | graph.Definition.Inferred =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop30 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Written =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop31 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Branch =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop32 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Family =>
        let s := alloc.vec.Vec.deref body.arms
        let iter ← core.slice.Slice.iter s
        exposure.collect.Flow.body_loop33 iter self1 id
      | graph.Definition.Alias target reference _ =>
        let self2 ←
          exposure.collect.Flow.expression self1 arena scopes facts map (id,
            id) target
        if reference
        then
          exposure.paths.Flow.reference self2 arena scopes facts map id target
        else ok self2
      | graph.Definition.Native _ =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop34 iter self1 arena scopes facts map id
          root id
    | scope.Ingress.Inline _ =>
      let self1 ← exposure.paths.Flow.opens self arena scopes facts map id
      match body.kind with
      | graph.Definition.Inferred =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop35 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Written =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop36 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Branch =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop37 iter self1 arena scopes facts map id
          root id
      | graph.Definition.Family =>
        let s := alloc.vec.Vec.deref body.arms
        let iter ← core.slice.Slice.iter s
        exposure.collect.Flow.body_loop38 iter self1 id
      | graph.Definition.Alias target reference _ =>
        let self2 ←
          exposure.collect.Flow.expression self1 arena scopes facts map (id,
            id) target
        if reference
        then
          exposure.paths.Flow.reference self2 arena scopes facts map id target
        else ok self2
      | graph.Definition.Native _ =>
        let s ← graph.Graph.bundle_items arena body.output
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            s
        exposure.collect.Flow.body_loop39 iter self1 arena scopes facts map id
          root id

@[rust_loop]
def exposure.collect.Flow.collect_loop0_loop0_loop0
  (iter : core.slice.iter.Iter graph.Node) (self : exposure.Flow)
  (arena : graph.Graph) (v : alloc.vec.Vec scope.Level)
  (v1 : alloc.vec.Vec graph.Instance) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec graph.Instance) (v3 : alloc.vec.Vec Bool)
  (v4 : alloc.vec.Vec (Option scope.Occurrence))
  (i2 : scope.Index graph.Member) (i3 : scope.Index scope.Binding)
  (i4 : scope.Index scope.Binding) (i5 : scope.Index Unit)
  (v5 : alloc.vec.Vec Bool) (v6 : alloc.vec.Vec Bool) (facts : structure.Facts)
  (map : overlay.Map) (id : graph.Instance) (holder : graph.Instance) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some n =>
    let self1 ←
      exposure.collect.Flow.expression self arena
        {
          levels := v,
          order := v1,
          earlier := i,
          start := i1,
          regions := v2,
          unused := v3,
          sites := v4,
          properties := i2,
          captures := i3,
          inferred := i4,
          excluded := i5,
          indexed := v5,
          module_reads := v6
        } facts map (id, holder) n
    exposure.collect.Flow.collect_loop0_loop0_loop0 iter1 self1 arena v v1 i i1
      v2 v3 v4 i2 i3 i4 i5 v5 v6 facts map id holder
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.collect_loop0_loop0
  (iter : core.slice.iter.Iter graph.Member) (self : exposure.Flow)
  (arena : graph.Graph) (v : alloc.vec.Vec scope.Level)
  (v1 : alloc.vec.Vec graph.Instance) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec graph.Instance) (v3 : alloc.vec.Vec Bool)
  (v4 : alloc.vec.Vec (Option scope.Occurrence))
  (i2 : scope.Index graph.Member) (i3 : scope.Index scope.Binding)
  (i4 : scope.Index scope.Binding) (i5 : scope.Index Unit)
  (v5 : alloc.vec.Vec Bool) (v6 : alloc.vec.Vec Bool) (facts : structure.Facts)
  (map : overlay.Map) (id : graph.Instance) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some m =>
    let p ← graph.Graph.property arena m
    let a ← graph.Graph.body arena p.body
    let (iter2, b) ←
      match a.assignment with
      | none => ok (iter1, false)
      | some d =>
        do
        let b1 ←
          match d with
          | graph.Deconstruction.Holder _ => ok true
          | graph.Deconstruction.Projection _ _ => ok false
          | graph.Deconstruction.Helper _ _ => ok false
        ok (iter1, b1)
    if b
    then
      let s ← graph.Graph.bundle_items arena a.output
      let iter3 ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          s
      let self1 ←
        exposure.collect.Flow.collect_loop0_loop0_loop0 iter3 self arena v v1 i
          i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts map id p.body
      exposure.collect.Flow.collect_loop0_loop0 iter2 self1 arena v v1 i i1 v2
        v3 v4 i2 i3 i4 i5 v5 v6 facts map id
    else
      exposure.collect.Flow.collect_loop0_loop0 iter2 self arena v v1 i i1 v2
        v3 v4 i2 i3 i4 i5 v5 v6 facts map id
partial_fixpoint

@[rust_loop]
def exposure.collect.Flow.collect_loop0
  (iter : core.slice.iter.Iter graph.Instance) (self : exposure.Flow)
  (arena : graph.Graph) (v : alloc.vec.Vec scope.Level)
  (v1 : alloc.vec.Vec graph.Instance) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec graph.Instance) (v3 : alloc.vec.Vec Bool)
  (v4 : alloc.vec.Vec (Option scope.Occurrence))
  (i2 : scope.Index graph.Member) (i3 : scope.Index scope.Binding)
  (i4 : scope.Index scope.Binding) (i5 : scope.Index Unit)
  (v5 : alloc.vec.Vec Bool) (v6 : alloc.vec.Vec Bool) (facts : structure.Facts)
  (map : overlay.Map) (root : Option graph.Instance) :
  Result exposure.Flow
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok self
  | some id =>
    let (b, m) ← budget.Meter.spend self.clock 1#usize
    if b
    then
      let self1 ←
        exposure.collect.Flow.body { self with clock := m } arena
          {
            levels := v,
            order := v1,
            earlier := i,
            start := i1,
            regions := v2,
            unused := v3,
            sites := v4,
            properties := i2,
            captures := i3,
            inferred := i4,
            excluded := i5,
            indexed := v5,
            module_reads := v6
          } facts map id root
      let a ← graph.Graph.body arena id
      let s := alloc.vec.Vec.deref a.properties
      let iter2 ← core.slice.Slice.iter s
      let self2 ←
        exposure.collect.Flow.collect_loop0_loop0 iter2 self1 arena v v1 i i1
          v2 v3 v4 i2 i3 i4 i5 v5 v6 facts map id
      exposure.collect.Flow.collect_loop0 iter1 self2 arena v v1 i i1 v2 v3 v4
        i2 i3 i4 i5 v5 v6 facts map root
    else ok { self with clock := m }
partial_fixpoint

def exposure.collect.Flow.collects
  (self : exposure.Flow) (arena : graph.Graph) (scopes : scope.Scopes)
  (facts : structure.Facts) (map : overlay.Map) (root : Option graph.Instance)
  :
  Result exposure.Flow
  := do
  let s := alloc.vec.Vec.deref scopes.order
  let iter ← core.slice.Slice.iter s
  exposure.collect.Flow.collect_loop0 iter self arena scopes.levels
    scopes.order scopes.earlier scopes.start scopes.regions scopes.unused
    scopes.sites scopes.properties scopes.captures scopes.inferred
    scopes.excluded scopes.indexed scopes.module_reads facts map root

def exposure.derive
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (root : Option graph.Instance) (selected : Bool)
  (clock : budget.Meter) :
  Result (exposure.Exposure × budget.Meter)
  := do
  if selected
  then
    let b := core.option.Option.is_some clock.failure
    if b
    then let e ← exposure.Exposure.withheld
         ok (e, clock)
    else
      let flow ← exposure.Flow.new arena scopes clock
      let flow1 ←
        exposure.collect.Flow.collects flow arena scopes facts map root
      let flow2 ← exposure.settle.Flow.solve flow1
      let members ← exposure.settle.Flow.classify flow2 arena
      let rows ← exposure.rows.Flow.row_inputs flow2 arena root
      let b1 := core.option.Option.is_some flow2.clock.failure
      if b1
      then let e ← exposure.Exposure.withheld
           ok (e, flow2.clock)
      else
        let b2 ← alloc.vec.Vec.is_empty scopes.regions
        if b2
        then
          ok
            ({
               complete := true,
               members,
               provisional := (alloc.vec.Vec.new Bool),
               rows,
               levels := flow2.levels,
               solved := (alloc.vec.Vec.new (Option exposure.published.Needs))
             }, flow2.clock)
        else
          let waiting ← exposure.provisional arena scopes
          let (solved, flow3) ←
            exposure.published.Flow.save flow2 arena scopes (alloc.vec.Vec.new
              (Option exposure.published.Needs))
          ok
            ({
               complete := true,
               members,
               provisional := waiting,
               rows,
               levels := flow3.levels,
               solved
             }, flow3.clock)
  else let e ← exposure.Exposure.withheld
       ok (e, clock)

def exposure.resume
  (arena : graph.Graph) (around : signature.roles.References)
  (family : graph.Instance) (body : graph.Instance)
  (earlier : exposure.Exposure) (clock : budget.Meter) :
  Result (exposure.Exposure × (alloc.vec.Vec exposure.Requirement) ×
    budget.Meter)
  := do
  let flow ← exposure.Flow.new arena around.scopes clock
  let flow1 ←
    exposure.collect.Flow.collects flow arena around.scopes around.facts
      around.map none
  let s := alloc.vec.Vec.deref earlier.solved
  let flow2 ← exposure.published.Flow.recall flow1 s
  let flow3 ← exposure.settle.Flow.solve flow2
  let s1 := alloc.vec.Vec.deref earlier.solved
  let (uncharged, flow4) ←
    exposure.published.Flow.uncharged flow3 arena s1 family body
  let b := core.option.Option.is_some flow4.clock.failure
  if b
  then
    ok ({ earlier with complete := false }, alloc.vec.Vec.new
      exposure.Requirement, flow4.clock)
  else
    let members ←
      exposure.published.Flow.publish flow4 arena around.scopes earlier.members
    let (solved, flow5) ←
      exposure.published.Flow.save flow4 arena around.scopes earlier.solved
    let v ← exposure.provisional arena around.scopes
    ok
      ({
         earlier
           with
           complete := true,
           members,
           provisional := v,
           levels := flow5.levels,
           solved
       }, uncharged, flow5.clock)

end katlang_kernel.planned
