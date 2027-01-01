import Generated.KatlangKernel

/-! The declarations that the planned changes of the Rust kernel change or
add. The same translator wrote them from a changed copy of the kernel. The source graph
guard belongs to the initial analysis and to clause selection, before a
fresh attempt and again before compilation. Host admission still uses
the ordinary meter. This file goes away
when the extraction is renewed with the changes. Until then it has two
differences. The stop for a signature that the replay does not confirm is
written as `Alternatives`, and `Rewrites.forwards` stands for
`Rewrites.forward`. -/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace katlang_kernel.planned

@[global_simps, irreducible]
def budget.MAX_WORK : Result Std.Usize := core.num.Usize.MAX / 16#usize

def budget.Meter.sized
  (source : budget.Size) (policy : budget.Policy) : Result budget.Meter := do
  let bytes ← budget.min policy.envelope budget.MAX_BYTES
  let size ← lift (core.num.Usize.saturating_add source.nodes source.edges)
  let (o, failure) ←
    match policy.cancel_at with
    | none =>
      do
      let i ← bytes / 32#usize
      let o1 ←
        if source.nodes > i
        then ok (some budget.Stop.Source)
        else
          do
          let i1 ← bytes / 8#usize
          if source.edges > i1
          then ok (some budget.Stop.Source)
          else ok none
      ok (none, o1)
    | some i =>
      do
      let o1 ←
        match i.val with
        | 0 => ok (some budget.Stop.Cancelled)
        | _ =>
          do
          let i1 ← bytes / 32#usize
          if source.nodes > i1
          then ok (some budget.Stop.Source)
          else
            let i2 ← bytes / 8#usize
            if source.edges > i2
            then ok (some budget.Stop.Source)
            else ok none
      ok (policy.cancel_at, o1)
  let i ← budget.scale size 1024#usize
  let i1 ← lift (core.num.Usize.saturating_add i 16384#usize)
  let i2 ← budget.MAX_WORK
  let i3 ← budget.min i2 i1
  let i4 ← budget.scale size 4096#usize
  let i5 ← lift (core.num.Usize.saturating_add i4 65536#usize)
  let i6 ← bytes / 1024#usize
  let i7 ← budget.scale size 128#usize
  let i8 ← lift (core.num.Usize.saturating_add i7 4096#usize)
  let i9 ← budget.min i6 i8
  let i10 ← bytes / 64#usize
  ok
    {
      work := 0#usize,
      reads := 0#usize,
      entries := 0#usize,
      storage := 0#usize,
      max_work := i3,
      max_reads := i5,
      max_entries := i9,
      max_storage := i10,
      failure,
      cancel_at := o
    }

def budget.overgrown
  (arena : graph.Graph) (policy : budget.Policy) : Result Bool := do
  let i := alloc.vec.Vec.len arena.rows
  let i1 := alloc.vec.Vec.len arena.patterns
  let lists ← lift (core.num.Usize.saturating_add i i1)
  let i2 := alloc.vec.Vec.len arena.nodes
  let i3 := alloc.vec.Vec.len arena.bodies
  let i4 ← lift (core.num.Usize.saturating_add i2 i3)
  let i5 := alloc.vec.Vec.len arena.levels
  let i6 ← lift (core.num.Usize.saturating_add i4 i5)
  let i7 ← lift (core.num.Usize.saturating_add i6 lists)
  let entries ← lift (core.num.Usize.saturating_add i7 lists)
  let i8 ← budget.min policy.envelope budget.MAX_BYTES
  let i9 ← i8 / 4#usize
  ok (entries > i9)

def budget.Meter.new
  (arena : graph.Graph) (policy : budget.Policy) : Result budget.Meter := do
  let s ← budget.Size.of arena
  budget.Meter.sized s policy

structure rewrite.Builder where
  source : scope.Index rewrite.Source
  key : catalog.Key
  ordinary : scope.Index Unit
  work : walk.Pending rewrite.Step
  own : Bool

def rewrite.forward.Builder.supply
  (self : rewrite.Builder) (b : graph.Capture) (src : rewrite.Source)
  (slot : Std.Usize) :
  Result rewrite.Builder
  := do
  let i := b.name
  let (_, i1) ← scope.Index.insert self.source i slot src
  let b1 ←
    match b.mode with
    | graph.Mode.Normal => ok false
    | graph.Mode.Collecting => ok true
    | graph.Mode.Meta => ok false
  if b1
  then
    let b2 ←
      match src.mode with
      | graph.Mode.Normal => ok false
      | graph.Mode.Collecting => ok true
      | graph.Mode.Meta => ok false
    if b2
    then ok { self with source := i1 }
    else
      let (b3, i2) ← scope.Index.insert self.ordinary i 0#usize ()
      if b3
      then
        let v ← alloc.vec.Vec.push self.key.symbols i
        ok
          {
            self
              with
              source := i1,
              key := { self.key with symbols := v },
              ordinary := i2
          }
      else ok { self with source := i1, ordinary := i2 }
  else ok { self with source := i1 }

@[rust_loop]
def rewrite.forward.Builder.group_loop
  (arena : graph.Graph) (self : rewrite.Builder) (id : graph.Instance)
  (cursor : walk.PatternWalk) :
  Result rewrite.Builder
  := do
  let (o, cursor1) ← walk.PatternWalk.next cursor arena
  match o with
  | none => ok self
  | some p =>
    match p.kind with
    | graph.PatternKind.Bind b =>
      let self1 ←
        rewrite.forward.Builder.supply self b { owner := id, mode := b.mode }
          1#usize
      rewrite.forward.Builder.group_loop arena self1 id cursor1
    | graph.PatternKind.Sequence _ =>
      rewrite.forward.Builder.group_loop arena self id cursor1
    | graph.PatternKind.List _ =>
      rewrite.forward.Builder.group_loop arena self id cursor1
    | graph.PatternKind.Unpack _ =>
      rewrite.forward.Builder.group_loop arena self id cursor1
    | graph.PatternKind.Number _ =>
      rewrite.forward.Builder.group_loop arena self id cursor1
    | graph.PatternKind.Text _ =>
      rewrite.forward.Builder.group_loop arena self id cursor1
    | graph.PatternKind.Boolean _ =>
      rewrite.forward.Builder.group_loop arena self id cursor1
partial_fixpoint

def rewrite.forward.Builder.group
  (self : rewrite.Builder) (arena : graph.Graph) (id : graph.Instance)
  (ps : graph.Patterns) :
  Result rewrite.Builder
  := do
  let cursor ← walk.PatternWalk.start ps
  rewrite.forward.Builder.group_loop arena self id cursor

def rewrite.Builder.new (own : Bool) : Result rewrite.Builder := do
  let key ← catalog.Key.new
  let i ← scope.Index.new rewrite.Source
  let i1 ← scope.Index.new Unit
  let p ← walk.Pending.new rewrite.Step
  ok { source := i, key, ordinary := i1, work := p, own }

@[rust_loop]
def rewrite.forward.Rewrites.arguments_loop
  (v : alloc.vec.Vec rewrite.Application) (b : Bool)
  (o : Option (graph.Instance × (Option Std.Usize)))
  (v1 : alloc.vec.Vec rewrite.forward.Fault)
  (v2 : alloc.vec.Vec rewrite.forward.Omission)
  (i : scope.Index rewrite.forward.Ordinary) (i1 : scope.Index rewrite.Source)
  (t : catalog.Table graph.Rows) (c : catalog.Catalog)
  (v3 : alloc.vec.Vec graph.Rows) (arena : graph.Graph) (scopes : scope.Scopes)
  (owner : graph.Instance) (meter : budget.Meter)
  (own : rewrite.forward.Contract) (missing : catalog.Catalog)
  (b1 : rewrite.Builder) (supplied : Bool) (first : Std.Usize)
  (items : Slice graph.Pattern) (i2 : Std.Usize) :
  Result ((alloc.vec.Vec rewrite.forward.Omission) × budget.Meter ×
    rewrite.Builder × Bool)
  := do
  let i3 := Slice.len items
  if i2 < i3
  then
    let b2 := core.option.Option.is_none meter.failure
    if b2
    then
      let (b3, meter1) ← budget.Meter.spend meter 1#usize
      let (v4, meter2, missing1, b4, supplied1) ←
        if b3
        then
          do
          let o1 ←
            core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
              graph.Pattern) items i2
          match o1 with
          | none => ok (v2, meter1, missing, b1, supplied)
          | some p =>
            let v5 ←
              rewrite.forward.Rewrites.verdict
                {
                  applications := v,
                  complete := b,
                  stopped := o,
                  issues := v1,
                  omissions := v2,
                  ordinary := i,
                  lifted := i1,
                  arranged := t,
                  calls := c,
                  bundles := v3
                } arena scopes own owner p
            match v5 with
            | rewrite.forward.Verdict.Reuse src =>
              let b5 ←
                match p.kind with
                | graph.PatternKind.Bind c1 =>
                  rewrite.forward.Builder.supply b1 c1 src 0#usize
                | graph.PatternKind.Sequence _ => ok b1
                | graph.PatternKind.List _ => ok b1
                | graph.PatternKind.Unpack _ => ok b1
                | graph.PatternKind.Number _ => ok b1
                | graph.PatternKind.Text _ => ok b1
                | graph.PatternKind.Boolean _ => ok b1
              ok (v2, meter1, missing, b5, true)
            | rewrite.forward.Verdict.Structure =>
              let o2 ← rewrite.forward.children p
              let b5 ←
                match o2 with
                | none => ok b1
                | some items1 =>
                  rewrite.forward.Builder.group b1 arena owner items1
              ok (v2, meter1, missing, b5, true)
            | rewrite.forward.Verdict.Omit =>
              ok (v2, meter1, missing, b1, supplied)
            | rewrite.forward.Verdict.Missing bound =>
              let k ← rewrite.forward.describe arena p
              let ((_, b5), missing2) ← catalog.Catalog.intern missing k
              let (v6, m, c1) ←
                if b5
                then
                  do
                  let i4 := alloc.vec.Vec.len v2
                  let cost ← if first = i4
                               then ok 3#usize
                               else ok 1#usize
                  let (b6, meter3) ← budget.Meter.allocate meter1 cost
                  let v7 ←
                    if b6
                    then
                      alloc.vec.Vec.push v2
                        ({ parameter := i2, bound, «unless» := none } :
                        rewrite.forward.Omission)
                    else ok v2
                  ok (v7, meter3, missing2)
                else ok (v2, meter1, missing2)
              ok (v6, m, c1, b1, supplied)
        else ok (v2, meter1, missing, b1, supplied)
      let i4 ← lift (core.num.Usize.saturating_add i2 1#usize)
      rewrite.forward.Rewrites.arguments_loop v b o v1 v4 i i1 t c v3 arena
        scopes owner meter2 own missing1 b4 supplied1 first items i4
    else ok (v2, meter, b1, supplied)
  else ok (v2, meter, b1, supplied)
partial_fixpoint

def rewrite.forward.Rewrites.arguments
  (self : rewrite.Rewrites) (arena : graph.Graph) (scopes : scope.Scopes)
  (owner : graph.Instance) (d : signature.seal.Demand) (meter : budget.Meter) :
  Result ((Option rewrite.Builder) × rewrite.Rewrites × budget.Meter)
  := do
  let (b, self1, meter1) ←
    rewrite.forward.Rewrites.refused_ordinary self arena scopes owner d meter
  if b
  then ok (none, self1, meter1)
  else
    let b1 := core.option.Option.is_some meter1.failure
    if b1
    then ok (none, self1, meter1)
    else
      let own ← rewrite.forward.Contract.new arena scopes owner
      let missing ← catalog.Catalog.new
      let b2 ← rewrite.Builder.new true
      let first := alloc.vec.Vec.len self1.omissions
      let items ← graph.Graph.items arena d.patterns
      let (v, meter2, b3, supplied) ←
        rewrite.forward.Rewrites.arguments_loop self1.applications
          self1.complete self1.stopped self1.issues self1.omissions
          self1.ordinary self1.lifted self1.arranged self1.calls self1.bundles
          arena scopes owner meter1 own missing b2 false first items 0#usize
      let «end» := alloc.vec.Vec.len v
      if first < «end»
      then
        let i ← lift (core.num.Usize.saturating_sub «end» first)
        let v1 ←
          alloc.vec.Vec.push self1.issues
            ({
               owner,
               problem :=
                 (rewrite.forward.Problem.Unsupplied
                   d
                   { first, «end», count := i })
             } : rewrite.forward.Fault)
        ok (none, { self1 with issues := v1, omissions := v }, meter2)
      else
        if supplied
        then
          let b4 := core.option.Option.is_some meter2.failure
          if b4
          then ok (none, { self1 with omissions := v }, meter2)
          else ok (some b3, { self1 with omissions := v }, meter2)
        else ok (none, { self1 with omissions := v }, meter2)

@[rust_loop]
def rewrite.forward.Rewrites.sources_loop
  (arena : graph.Graph) (self : rewrite.Rewrites) (scopes : scope.Scopes)
  (id : graph.Instance) (meter : budget.Meter) (builder : rewrite.Builder)
  (cursor : walk.PatternWalk) :
  Result ((Option rewrite.Builder) × budget.Meter)
  := do
  let (o, cursor1) ← walk.PatternWalk.next cursor arena
  match o with
  | none =>
    let b := core.option.Option.is_some meter.failure
    if b
    then ok (none, meter)
    else ok (some builder, meter)
  | some p =>
    let (b, meter1) ← budget.Meter.spend meter 1#usize
    if b
    then
      match p.kind with
      | graph.PatternKind.Bind b1 =>
        let o1 ← rewrite.Rewrites.binding self scopes id b1.name
        match o1 with
        | none => ok (none, meter1)
        | some src =>
          let builder1 ←
            rewrite.forward.Builder.supply builder b1 src 0#usize
          rewrite.forward.Rewrites.sources_loop arena self scopes id meter1
            builder1 cursor1
      | graph.PatternKind.Sequence _ =>
        rewrite.forward.Rewrites.sources_loop arena self scopes id meter1
          builder cursor1
      | graph.PatternKind.List _ =>
        rewrite.forward.Rewrites.sources_loop arena self scopes id meter1
          builder cursor1
      | graph.PatternKind.Unpack _ =>
        rewrite.forward.Rewrites.sources_loop arena self scopes id meter1
          builder cursor1
      | graph.PatternKind.Number _ =>
        rewrite.forward.Rewrites.sources_loop arena self scopes id meter1
          builder cursor1
      | graph.PatternKind.Text _ =>
        rewrite.forward.Rewrites.sources_loop arena self scopes id meter1
          builder cursor1
      | graph.PatternKind.Boolean _ =>
        rewrite.forward.Rewrites.sources_loop arena self scopes id meter1
          builder cursor1
    else
      rewrite.forward.Rewrites.sources_loop arena self scopes id meter1 builder
        cursor1
partial_fixpoint

def rewrite.forward.Rewrites.sources
  (self : rewrite.Rewrites) (arena : graph.Graph) (scopes : scope.Scopes)
  (id : graph.Instance) (d : signature.seal.Demand) (meter : budget.Meter) :
  Result ((Option rewrite.Builder) × budget.Meter)
  := do
  let builder ← rewrite.Builder.new false
  let cursor ← walk.PatternWalk.start d.patterns
  rewrite.forward.Rewrites.sources_loop arena self scopes id meter builder
    cursor

def rewrite.Builder.emit
  (self : rewrite.Builder) (arena : graph.Graph) (map : overlay.Map)
  (kind : graph.PatternKind) (own : Bool) (parent : graph.Rows) :
  Result (rewrite.Builder × graph.Graph × overlay.Map)
  := do
  match kind with
  | graph.PatternKind.Bind b =>
    let slot ← if own
                 then ok 1#usize
                 else ok 0#usize
    let i := b.name
    let o ← scope.Index.get self.source i slot
    match o with
    | none => ok (self, arena, map)
    | some src =>
      let (n, arena1, map1) ←
        rewrite.generated arena map (graph.Term.Parameter b.name)
          (overlay.Origin.Forwarding b.name)
      let b1 ←
        match b.mode with
        | graph.Mode.Normal => ok false
        | graph.Mode.Collecting => ok true
        | graph.Mode.Meta => ok false
      let (arena2, map2, n1) ←
        if b1
        then
          if own
          then
            do
            let (n2, arena3, map3) ←
              rewrite.generated arena1 map1 (graph.Term.Spread n none)
                (overlay.Origin.Forwarding b.name)
            ok (arena3, map3, n2)
          else
            do
            let b2 ←
              match src.mode with
              | graph.Mode.Normal => ok false
              | graph.Mode.Collecting => ok true
              | graph.Mode.Meta => ok false
            if b2
            then
              let (n2, arena3, map3) ←
                rewrite.generated arena1 map1 (graph.Term.Spread n none)
                  (overlay.Origin.Forwarding b.name)
              ok (arena3, map3, n2)
            else ok (arena1, map1, n)
        else ok (arena1, map1, n)
      let arena3 ← rewrite.put arena2 parent n1
      ok (self, arena3, map2)
  | graph.PatternKind.Sequence items =>
    let (children, arena1) ←
      graph.Graph.bundle arena (alloc.vec.Vec.new graph.Node)
    let p ←
      walk.Pending.push self.work (rewrite.Step.Close children parent (¬
        true))
    let p1 ← walk.Pending.push p (rewrite.Step.Item items 0#usize children)
    ok ({ self with work := p1 }, arena1, map)
  | graph.PatternKind.List items =>
    let (children, arena1) ←
      graph.Graph.bundle arena (alloc.vec.Vec.new graph.Node)
    let p ←
      walk.Pending.push self.work (rewrite.Step.Close children parent (¬
        false))
    let p1 ← walk.Pending.push p (rewrite.Step.Item items 0#usize children)
    ok ({ self with work := p1 }, arena1, map)
  | graph.PatternKind.Unpack items =>
    let (children, arena1) ←
      graph.Graph.bundle arena (alloc.vec.Vec.new graph.Node)
    let p ←
      walk.Pending.push self.work (rewrite.Step.Close children parent (¬
        false))
    let p1 ← walk.Pending.push p (rewrite.Step.Item items 0#usize children)
    ok ({ self with work := p1 }, arena1, map)
  | graph.PatternKind.Number _ => ok (self, arena, map)
  | graph.PatternKind.Text _ => ok (self, arena, map)
  | graph.PatternKind.Boolean _ => ok (self, arena, map)

@[rust_loop]
def rewrite.Builder.part_loop
  (self : rewrite.Builder) (arena : graph.Graph) (map : overlay.Map)
  (patterns : graph.Patterns) («until» : Std.Usize) :
  Result ((scope.Index rewrite.Source) × catalog.Key × (scope.Index Unit) ×
    (walk.Pending rewrite.Step) × Bool × graph.Graph × overlay.Map)
  := do
  let (o, p) ← walk.Pending.pop self.work
  match o with
  | none => ok (self.source, self.key, self.ordinary, p, self.own, arena, map)
  | some next =>
    match next with
    | rewrite.Step.Item list i parent =>
      if list != patterns
      then
        let s ← graph.Graph.items arena list
        let o1 ←
          core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
            graph.Pattern) s i
        match o1 with
        | none =>
          rewrite.Builder.part_loop { self with work := p } arena map patterns
            «until»
        | some p1 =>
          let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
          let p2 ← walk.Pending.push p (rewrite.Step.Item list i1 parent)
          if self.own
          then
            let (self1, arena1, map1) ←
              rewrite.Builder.emit { self with work := p2 } arena map
                p1.kind (list != patterns) parent
            rewrite.Builder.part_loop self1 arena1 map1 patterns «until»
          else
            let (self1, arena1, map1) ←
              rewrite.Builder.emit { self with work := p2 } arena map
                p1.kind false parent
            rewrite.Builder.part_loop self1 arena1 map1 patterns «until»
      else
        if i < «until»
        then
          let s ← graph.Graph.items arena list
          let o1 ←
            core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
              graph.Pattern) s i
          match o1 with
          | none =>
            rewrite.Builder.part_loop { self with work := p } arena map
              patterns «until»
          | some p1 =>
            let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
            let p2 ← walk.Pending.push p (rewrite.Step.Item list i1 parent)
            if self.own
            then
              let (self1, arena1, map1) ←
                rewrite.Builder.emit { self with work := p2 } arena map
                  p1.kind (list != patterns) parent
              rewrite.Builder.part_loop self1 arena1 map1 patterns «until»
            else
              let (self1, arena1, map1) ←
                rewrite.Builder.emit { self with work := p2 } arena map
                  p1.kind false parent
              rewrite.Builder.part_loop self1 arena1 map1 patterns «until»
        else
          rewrite.Builder.part_loop { self with work := p } arena map patterns
            «until»
    | rewrite.Step.Close children parent list =>
      let (rebuilt, arena1, map1) ← rewrite.group arena map children list
      let arena2 ← rewrite.put arena1 parent rebuilt
      rewrite.Builder.part_loop { self with work := p } arena2 map1 patterns
        «until»
partial_fixpoint

def rewrite.Builder.part
  (self : rewrite.Builder) (arena : graph.Graph) (map : overlay.Map)
  (patterns : graph.Patterns) («from» : Std.Usize) («until» : Std.Usize) :
  Result (graph.Rows × rewrite.Builder × graph.Graph × overlay.Map)
  := do
  let (output, arena1) ←
    graph.Graph.bundle arena (alloc.vec.Vec.new graph.Node)
  let p ←
    walk.Pending.push self.work (rewrite.Step.Item patterns «from» output)
  let (i, k, i1, p1, b, arena2, map1) ←
    rewrite.Builder.part_loop { self with work := p } arena1 map patterns
      «until»
  ok (output, { source := i, key := k, ordinary := i1, work := p1, own := b },
    arena2, map1)

def rewrite.Builder.build
  (self : rewrite.Builder) (arena : graph.Graph) (map : overlay.Map)
  (patterns : graph.Patterns) :
  Result (graph.Rows × rewrite.Builder × graph.Graph × overlay.Map)
  := do
  let s ← graph.Graph.items arena patterns
  let i := Slice.len s
  rewrite.Builder.part self arena map patterns 0#usize i

def rewrite.forward.Rewrites.forwards
  (self : rewrite.Rewrites) (arena : graph.Graph) (map : overlay.Map)
  (scopes : scope.Scopes) (choices : signature.Selection)
  («at» : (graph.Instance × graph.Node)) (meter : budget.Meter) :
  Result (graph.Node × rewrite.Rewrites × graph.Graph × overlay.Map ×
    budget.Meter)
  := do
  let (owner, n) := «at»
  let usage ← signature.System.usage choices.system n
  match usage.callee with
  | none => ok (n, self, arena, map, meter)
  | some callee =>
    let closed ← signature.equations.closed arena owner
    let (n1, lone) ←
      if closed
      then
        do
        let l ← scope.Scopes.level scopes owner
        let i := alloc.vec.Vec.len l.written
        if i = 1#usize
        then
          let a ← graph.Graph.body arena owner
          let o ← graph.Graph.only arena a.output
          match o with
          | none => ok (n, false)
          | some row =>
            let b ← if row = n
                      then ok true
                      else ok false
            ok (n, b)
        else ok (n, false)
      else ok (n, false)
    let s ← signature.System.signature choices.system callee
    match s with
    | signature.Signature.Known _ =>
      if lone
      then
        let o ← signature.seal.Selection.contract choices callee
        match o with
        | none => ok (n1, self, arena, map, meter)
        | some patterns =>
          let s1 ← graph.Graph.items arena patterns
          let b ← core.slice.Slice.is_empty s1
          if b
          then ok (n1, self, arena, map, meter)
          else
            let (o1, self1, meter1) ←
              rewrite.forward.Rewrites.arguments self arena scopes owner
                { reference := n1, callee, patterns } meter
            match o1 with
            | none => ok (n1, self1, arena, map, meter1)
            | some builder =>
              let (args, _, arena1, map1) ←
                rewrite.Builder.build builder arena map patterns
              let (call, arena2, map2) ← rewrite.invoke arena1 map1 n1 args
              let v ←
                alloc.vec.Vec.push self1.applications
                  ({
                     owner,
                     demand := { reference := n1, callee, patterns },
                     call,
                     arguments := args,
                     forwarding := true
                   } : rewrite.Application)
              ok (call, { self1 with applications := v }, arena2, map2, meter1)
      else ok (n1, self, arena, map, meter)
    | signature.Signature.Family why =>
      if lone
      then
        let (b, meter1) ← budget.Meter.allocate meter 2#usize
        if b
        then
          let v ←
            alloc.vec.Vec.push self.issues
              ({
                 owner,
                 problem := (rewrite.forward.Problem.Family n1 callee why lone)
               } : rewrite.forward.Fault)
          ok (n1, { self with issues := v }, arena, map, meter1)
        else ok (n1, self, arena, map, meter1)
      else
        if closed
        then ok (n1, self, arena, map, meter)
        else
          let b ← signature.Selection.value choices usage.role
          if b
          then
            let (b1, meter1) ← budget.Meter.allocate meter 2#usize
            if b1
            then
              let v ←
                alloc.vec.Vec.push self.issues
                  ({
                     owner,
                     problem :=
                       (rewrite.forward.Problem.Family n1 callee why lone)
                   } : rewrite.forward.Fault)
              ok (n1, { self with issues := v }, arena, map, meter1)
            else ok (n1, self, arena, map, meter1)
          else ok (n1, self, arena, map, meter)
    | signature.Signature.Absent =>
      if lone
      then
        let o ← signature.seal.Selection.contract choices callee
        match o with
        | none => ok (n1, self, arena, map, meter)
        | some patterns =>
          let s1 ← graph.Graph.items arena patterns
          let b ← core.slice.Slice.is_empty s1
          if b
          then ok (n1, self, arena, map, meter)
          else
            let (o1, self1, meter1) ←
              rewrite.forward.Rewrites.arguments self arena scopes owner
                { reference := n1, callee, patterns } meter
            match o1 with
            | none => ok (n1, self1, arena, map, meter1)
            | some builder =>
              let (args, _, arena1, map1) ←
                rewrite.Builder.build builder arena map patterns
              let (call, arena2, map2) ← rewrite.invoke arena1 map1 n1 args
              let v ←
                alloc.vec.Vec.push self1.applications
                  ({
                     owner,
                     demand := { reference := n1, callee, patterns },
                     call,
                     arguments := args,
                     forwarding := true
                   } : rewrite.Application)
              ok (call, { self1 with applications := v }, arena2, map2, meter1)
      else ok (n1, self, arena, map, meter)

@[rust_loop]
def rewrite.Rewrites.install_loop
  (arena : graph.Graph) (self : rewrite.Rewrites) (id : graph.Instance)
  (meter : budget.Meter) (cursor : walk.PatternWalk) :
  Result (rewrite.Rewrites × budget.Meter)
  := do
  let (o, cursor1) ← walk.PatternWalk.next cursor arena
  match o with
  | none => ok (self, meter)
  | some p =>
    match p.kind with
    | graph.PatternKind.Bind b =>
      let i := b.name
      let o1 ← scope.Index.get self.lifted id i
      let b1 := core.option.Option.is_none o1
      if b1
      then
        let (b2, meter1) ← budget.Meter.allocate meter 1#usize
        if b2
        then
          let (_, i1) ←
            scope.Index.insert self.lifted id i
              ({ owner := id, mode := b.mode } : rewrite.Source)
          rewrite.Rewrites.install_loop arena { self with lifted := i1 } id
            meter1 cursor1
        else rewrite.Rewrites.install_loop arena self id meter1 cursor1
      else rewrite.Rewrites.install_loop arena self id meter cursor1
    | graph.PatternKind.Sequence _ =>
      rewrite.Rewrites.install_loop arena self id meter cursor1
    | graph.PatternKind.List _ =>
      rewrite.Rewrites.install_loop arena self id meter cursor1
    | graph.PatternKind.Unpack _ =>
      rewrite.Rewrites.install_loop arena self id meter cursor1
    | graph.PatternKind.Number _ =>
      rewrite.Rewrites.install_loop arena self id meter cursor1
    | graph.PatternKind.Text _ =>
      rewrite.Rewrites.install_loop arena self id meter cursor1
    | graph.PatternKind.Boolean _ =>
      rewrite.Rewrites.install_loop arena self id meter cursor1
partial_fixpoint

def rewrite.Rewrites.install
  (self : rewrite.Rewrites) (arena : graph.Graph)
  (choices : signature.Selection) (id : graph.Instance) (meter : budget.Meter)
  :
  Result (rewrite.Rewrites × graph.Graph × budget.Meter)
  := do
  let o ← signature.System.key choices.system id
  match o with
  | none => ok (self, arena, meter)
  | some k =>
    let s := alloc.vec.Vec.deref choices.plans
    let o1 ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
        signature.seal.Plan) s k
    match o1 with
    | none => ok (self, arena, meter)
    | some plan =>
      let (a, edit_back) ← graph.Graph.edit arena id
      let i := plan.own
      let i1 := plan.parameters
      if i != i1
      then
        let cursor ← walk.PatternWalk.start plan.parameters
        let arena1 := edit_back { a with parameters := plan.parameters }
        let (self1, meter1) ←
          rewrite.Rewrites.install_loop arena1 self id meter cursor
        ok (self1, arena1, meter1)
      else
        let arena1 := edit_back { a with parameters := plan.parameters }
        ok (self, arena1, meter)

def rewrite.Rewrites.suffix
  (self : rewrite.Rewrites) (arena : graph.Graph) (map : overlay.Map)
  (b : rewrite.Builder) (patterns : graph.Patterns) (t : signature.lists.Form)
  :
  Result (graph.Rows × rewrite.Rewrites × graph.Graph × overlay.Map ×
    rewrite.Builder)
  := do
  let i := t.shared
  let key ← scope.pair 0#usize i
  let o ← rewrite.Rewrites.cached self key
  match o with
  | none =>
    let s ← graph.Graph.items arena patterns
    let i1 := Slice.len s
    let (rows, b1, arena1, map1) ←
      rewrite.Builder.part b arena map patterns t.head i1
    let self1 ← rewrite.Rewrites.register self key rows
    ok (rows, self1, arena1, map1, b1)
  | some rows => ok (rows, self, arena, map, b)

def rewrite.Rewrites.composed
  (self : rewrite.Rewrites) (arena : graph.Graph) (map : overlay.Map)
  (b : rewrite.Builder) (patterns : graph.Patterns) (t : signature.lists.Form)
  :
  Result (graph.Rows × rewrite.Rewrites × graph.Graph × overlay.Map ×
    rewrite.Builder)
  := do
  let (first, b1, arena1, map1) ←
    rewrite.Builder.part b arena map patterns 0#usize t.head
  let (tail, self1, arena2, map2, b2) ←
    rewrite.Rewrites.suffix self arena1 map1 b1 patterns t
  let arena3 ← rewrite.Rewrites.composed_loop arena2 first tail 0#usize
  ok (first, self1, arena3, map2, b2)

def rewrite.records (arena : graph.Graph) : Result Std.Usize := do
  let i := alloc.vec.Vec.len arena.nodes
  let i1 := alloc.vec.Vec.len arena.rows
  ok (core.num.Usize.saturating_add i i1)

def rewrite.Rewrites.share
  (self : rewrite.Rewrites) (arena : graph.Graph) (map : overlay.Map)
  (builder : rewrite.Builder) (choices : signature.Selection)
  (owner : graph.Instance) (d : signature.seal.Demand) :
  Result (graph.Rows × rewrite.Rewrites × graph.Graph × overlay.Map)
  := do
  let i := d.patterns
  let key ← scope.pair 0#usize i
  let o ← signature.System.key choices.system owner
  let b := core.option.Option.is_none o
  let key1 ←
    if b
    then
      do
      let key2 ← scope.pair 1#usize owner
      let v ← alloc.vec.Vec.push key2.symbols i
      ok { key2 with symbols := v }
    else ok key
  let b1 ← signature.Selection.uniform choices d
  let key2 ←
    if b1
    then ok key1
    else overlay.Map.view_key map arena d.reference key1
  let s := alloc.vec.Vec.deref builder.key.symbols
  let iter ← core.slice.Slice.iter s
  let key3 ← rewrite.Rewrites.share_loop iter key2
  let o1 ← rewrite.Rewrites.cached self key3
  match o1 with
  | none =>
    let b2 ← signature.bundles.Selection.divided choices key3
    let (self1, arena1, map1, args) ←
      if b2
      then
        do
        let o2 ← signature.bundles.Selection.composed choices d.patterns
        match o2 with
        | none =>
          let (args1, _, arena2, map2) ←
            rewrite.Builder.build builder arena map d.patterns
          ok (self, arena2, map2, args1)
        | some part =>
          let (args1, self2, arena2, map2, _) ←
            rewrite.Rewrites.composed self arena map builder d.patterns part
          ok (self2, arena2, map2, args1)
      else
        do
        let (args1, _, arena2, map2) ←
          rewrite.Builder.build builder arena map d.patterns
        ok (self, arena2, map2, args1)
    let self2 ← rewrite.Rewrites.register self1 key3 args
    ok (args, self2, arena1, map1)
  | some args => ok (args, self, arena, map)

def rewrite.Rewrites.demanded
  (self : rewrite.Rewrites) (arena : graph.Graph) (map : overlay.Map)
  (scopes : scope.Scopes) (choices : signature.Selection)
  («at» : (graph.Instance × graph.Node)) (meter : budget.Meter) :
  Result ((Option (signature.seal.Demand × graph.Rows)) × rewrite.Rewrites ×
    graph.Graph × overlay.Map × budget.Meter)
  := do
  let (owner, n) := «at»
  let usage ← signature.System.usage choices.system n
  match usage.demand with
  | none => ok (none, self, arena, map, meter)
  | some d =>
    if usage.blocked
    then ok (none, self, arena, map, meter)
    else
      let i := d.patterns
      let key ← scope.pair owner i
      let b ← signature.Selection.uniform choices d
      let key1 ←
        if b
        then ok key
        else overlay.Map.view_key map arena d.reference key
      let i1 := alloc.vec.Vec.len key1.symbols
      let (b1, meter1) ← budget.Meter.spend meter i1
      if b1
      then
        let o ← catalog.Table.get self.arranged key1
        match o with
        | none =>
          let (o1, meter2) ←
            rewrite.forward.Rewrites.sources self arena scopes owner d meter1
          match o1 with
          | none => ok (none, self, arena, map, meter2)
          | some b2 =>
            let (rows, self1, arena1, map1) ←
              rewrite.Rewrites.share self arena map b2 choices owner d
            let t ← catalog.Table.insert self1.arranged key1 rows
            ok (some (d, rows), { self1 with arranged := t }, arena1, map1,
              meter2)
        | some rows => ok (some (d, rows), self, arena, map, meter1)
      else ok (none, self, arena, map, meter1)

def rewrite.Rewrites.occurrence
  (self : rewrite.Rewrites) (arena : graph.Graph) (map : overlay.Map)
  (scopes : scope.Scopes) (choices : signature.Selection)
  («at» : (graph.Instance × graph.Node)) (meter : budget.Meter) :
  Result (rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter)
  := do
  let (owner, n) := «at»
  let before ← rewrite.records arena
  let usage ← signature.System.usage choices.system n
  let (map1, certain) ←
    match usage.miss_guard with
    | none => ok (map, false)
    | some k =>
      do
      let b ← signature.Selection.value choices (signature.Role.Guarded k)
      if b
      then let map2 ← overlay.Map.confirm map n
           ok (map2, usage.decisive)
      else ok (map, false)
  let (out, self1, arena1, map2, meter1) ←
    rewrite.forward.Rewrites.forwards self arena map1 scopes choices «at»
      meter
  let (arena2, map3, out1) ←
    if out = n
    then
      do
      let (out2, map4, arena3) ← overlay.Map.children map2 arena1 n
      ok (arena3, map4, out2)
    else ok (arena1, map2, out)
  let map4 ←
    if certain
    then
      do
      let place ← overlay.Map.at map3 out1
      let route ←
        match place.route with
        | structure.Route.Pending => ok structure.Route.Pending
        | structure.Route.Declared _ => ok place.route
        | structure.Route.BranchOnly _ => ok place.route
        | structure.Route.Failure => ok structure.Route.Failure
        | structure.Route.Intrinsic m kind =>
          do
          let i ←
            match m with
            | structure.Miss.May => ok kind
            | structure.Miss.Always => ok kind
          ok (structure.Route.Intrinsic structure.Miss.Always i)
        | structure.Route.Extension _ =>
          ok (structure.Route.Extension structure.Miss.Always)
      overlay.Map.stamp map3 out1 route place.fallback
    else ok map3
  let (o, self2, arena3, map5, meter2) ←
    rewrite.Rewrites.demanded self1 arena2 map4 scopes choices «at» meter1
  let (self3, arena4, map6, out2) ←
    match o with
    | none => ok (self2, arena3, map5, out1)
    | some p =>
      do
      let (d, args) := p
      let (out3, self4, arena5, map7) ←
        rewrite.Rewrites.insert_call self2 arena3 map5 owner d out1 args
      ok (self4, arena5, map7, out3)
  let (out3, arena5, map7) ←
    rewrite.Rewrites.lifted_receiver arena4 map6 choices n out2
  let (arena6, map8, out4) ←
    match usage.marker with
    | none => ok (arena5, map7, out3)
    | some marker =>
      do
      let b ← rewrite.Rewrites.marked_call arena5 map7 out3
      if b
      then
        let o1 ← overlay.Map.source map7 n
        match o1 with
        | none => ok (arena5, map7, out3)
        | some raw =>
          let o2 ← scope.Scopes.position scopes raw
          let b1 ←
            match o2 with
            | none => ok false
            | some p =>
              match p with
              | walk.Position.Open => ok false
              | walk.Position.Output _ => ok true
              | walk.Position.Assignment => ok true
              | walk.Position.Grace => ok false
              | walk.Position.Callee => ok false
              | walk.Position.Argument _ => ok true
              | walk.Position.Receiver => ok false
              | walk.Position.Fallback => ok false
              | walk.Position.Selected => ok false
              | walk.Position.Selector => ok true
              | walk.Position.Item => ok true
              | walk.Position.Operand => ok false
              | walk.Position.Expanded => ok true
          if b1
          then
            let (out5, map9, arena7) ←
              overlay.Map.spread map7 arena5 out3 marker
            ok (arena7, map9, out5)
          else ok (arena5, map7, out3)
      else ok (arena5, map7, out3)
  let map9 ← overlay.Map.replace map8 n out4
  let i ← rewrite.records arena6
  let i1 ← lift (core.num.Usize.saturating_sub i before)
  let (_, meter3) ← budget.Meter.allocate meter2 i1
  ok (self3, arena6, map9, meter3)

@[rust_loop]
def rewrite.Rewrites.body_loop1
  (self : rewrite.Rewrites) (arena : graph.Graph) (map : overlay.Map)
  (scopes : scope.Scopes) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec signature.Key))
  (v1 : alloc.vec.Vec signature.Equation) (i : Std.Usize)
  (v2 : alloc.vec.Vec signature.Use) (v3 : alloc.vec.Vec signature.Signature)
  (v4 : alloc.vec.Vec (alloc.vec.Vec graph.Name))
  (v5 : alloc.vec.Vec graph.Instance)
  (v6 : alloc.vec.Vec (alloc.vec.Vec graph.Node))
  (v7 : alloc.vec.Vec signature.seal.Plan)
  (i1 : scope.Index signature.lists.Form) (t : catalog.Table Bool)
  (i2 : scope.Index Bool) (v8 : alloc.vec.Vec signature.origins.Cycle)
  (v9 : alloc.vec.Vec (Option signature.Answer))
  (v10 : alloc.vec.Vec signature.Refusal)
  (v11 : alloc.vec.Vec (Option (Std.Usize × Std.Usize × Std.Usize)))
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (i9 : Std.Usize)
  (i10 : Std.Usize) (i11 : Std.Usize) (i12 : Std.Usize) (i13 : Std.Usize)
  (o1 : Option budget.Stop) (o2 : Option Std.Usize)
  (order : alloc.vec.Vec graph.Node) (j : Std.Usize) :
  Result (rewrite.Rewrites × graph.Graph × overlay.Map × Std.Usize ×
    Std.Usize × Std.Usize × Std.Usize × Std.Usize × Std.Usize × Std.Usize
    × Std.Usize × (Option budget.Stop) × (Option Std.Usize))
  := do
  if j > 0#usize
  then
    let b1 := core.option.Option.is_none o1
    if b1
    then
      let j1 ← lift (core.num.Usize.saturating_sub j 1#usize)
      let s := alloc.vec.Vec.deref order
      let o3 ←
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice graph.Node)
          s j1
      match o3 with
      | none =>
        rewrite.Rewrites.body_loop1 self arena map scopes b v v1 i v2 v3 v4 v5
          v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5 i6 i7 i8 i9 i10 i11 i12 i13 o1
          o2 order j1
      | some n =>
        let (self1, arena1, map1, meter) ←
          rewrite.Rewrites.occurrence self arena map scopes
            {
              finished := b,
              system :=
                {
                  units := v,
                  equations := v1,
                  earlier := i,
                  uses := v2,
                  signatures := v3,
                  conflicts := v4,
                  order := v5,
                  rows := v6
                },
              plans := v7,
              forms := i1,
              bundles := t,
              gates := i2,
              cycles := v8,
              answers := v9,
              refusals := v10,
              ranges := v11,
              rounds := i3,
              classifications := i4,
              interrupted := o
            } (i5, n)
            {
              work := i6,
              reads := i7,
              entries := i8,
              storage := i9,
              max_work := i10,
              max_reads := i11,
              max_entries := i12,
              max_storage := i13,
              failure := o1,
              cancel_at := o2
            }
        let b2 := core.option.Option.is_some meter.failure
        if b2
        then
          rewrite.Rewrites.body_loop1
            { self1 with stopped := (some (i5, some j1)) } arena1 map1 scopes b
            v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5
            meter.work meter.reads meter.entries meter.storage meter.max_work
            meter.max_reads meter.max_entries meter.max_storage meter.failure
            meter.cancel_at order j1
        else
          rewrite.Rewrites.body_loop1 self1 arena1 map1 scopes b v v1 i v2 v3
            v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5 meter.work meter.reads
            meter.entries meter.storage meter.max_work meter.max_reads
            meter.max_entries meter.max_storage meter.failure meter.cancel_at
            order j1
    else ok (self, arena, map, i6, i7, i8, i9, i10, i11, i12, i13, o1, o2)
  else ok (self, arena, map, i6, i7, i8, i9, i10, i11, i12, i13, o1, o2)
partial_fixpoint

def rewrite.Rewrites.body
  (self : rewrite.Rewrites) (arena : graph.Graph) (map : overlay.Map)
  (scopes : scope.Scopes) (choices : signature.Selection) (id : graph.Instance)
  (meter : budget.Meter) :
  Result (rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter)
  := do
  let (self1, arena1, meter1) ←
    rewrite.Rewrites.install self arena choices id meter
  let s := alloc.vec.Vec.deref choices.system.rows
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      graph.Node)) s id
  match o with
  | none =>
    let l ← scope.Scopes.level scopes id
    let s1 := alloc.vec.Vec.deref l.written
    let iter ← core.slice.Slice.iter s1
    let arena2 ← rewrite.Rewrites.body_loop0 iter arena1 map id id
    let arena3 ← overlay.Map.publish map arena2 id
    ok (self1, arena3, map, meter1)
  | some order =>
    let j := alloc.vec.Vec.len order
    let b := core.option.Option.is_some meter1.failure
    let self2 ←
      if b
      then ok { self1 with stopped := (some (id, some j)) }
      else ok self1
    let (self3, arena2, map1, i, i1, i2, i3, i4, i5, i6, i7, o1, o2) ←
      rewrite.Rewrites.body_loop1 self2 arena1 map scopes choices.finished
        choices.system.units choices.system.equations choices.system.earlier
        choices.system.uses choices.system.signatures choices.system.conflicts
        choices.system.order choices.system.rows choices.plans choices.forms
        choices.bundles choices.gates choices.cycles choices.answers
        choices.refusals choices.ranges choices.rounds choices.classifications
        choices.interrupted id meter1.work meter1.reads meter1.entries
        meter1.storage meter1.max_work meter1.max_reads meter1.max_entries
        meter1.max_storage meter1.failure meter1.cancel_at order j
    let l ← scope.Scopes.level scopes id
    let s1 := alloc.vec.Vec.deref l.written
    let iter ← core.slice.Slice.iter s1
    let arena3 ← rewrite.Rewrites.body_loop2 iter arena2 map1 id id
    let arena4 ← overlay.Map.publish map1 arena3 id
    ok (self3, arena4, map1,
      {
        work := i,
        reads := i1,
        entries := i2,
        storage := i3,
        max_work := i4,
        max_reads := i5,
        max_entries := i6,
        max_storage := i7,
        failure := o1,
        cancel_at := o2
      })

@[rust_loop]
def rewrite.prepared_loop
  (iter : core.slice.iter.Iter graph.Instance) (arena : graph.Graph)
  (map : overlay.Map) (scopes : scope.Scopes) (facts : structure.Facts)
  (b : Bool) (v : alloc.vec.Vec (alloc.vec.Vec signature.Key))
  (v1 : alloc.vec.Vec signature.Equation) (i : Std.Usize)
  (v2 : alloc.vec.Vec signature.Use) (v3 : alloc.vec.Vec signature.Signature)
  (v4 : alloc.vec.Vec (alloc.vec.Vec graph.Name))
  (v5 : alloc.vec.Vec graph.Instance)
  (v6 : alloc.vec.Vec (alloc.vec.Vec graph.Node))
  (v7 : alloc.vec.Vec signature.seal.Plan)
  (i1 : scope.Index signature.lists.Form) (t : catalog.Table Bool)
  (i2 : scope.Index Bool) (v8 : alloc.vec.Vec signature.origins.Cycle)
  (v9 : alloc.vec.Vec (Option signature.Answer))
  (v10 : alloc.vec.Vec signature.Refusal)
  (v11 : alloc.vec.Vec (Option (Std.Usize × Std.Usize × Std.Usize)))
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option Std.Usize)
  (meter : budget.Meter) (result : rewrite.Rewrites) :
  Result (graph.Graph × overlay.Map × budget.Meter × rewrite.Rewrites)
  := do
  let (o1, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o1 with
  | none => ok (arena, map, meter, result)
  | some id =>
    let l ← scope.Scopes.level scopes id
    let b1 ←
      signature.Selection.refused
        {
          finished := b,
          system :=
            {
              units := v,
              equations := v1,
              earlier := i,
              uses := v2,
              signatures := v3,
              conflicts := v4,
              order := v5,
              rows := v6
            },
          plans := v7,
          forms := i1,
          bundles := t,
          gates := i2,
          cycles := v8,
          answers := v9,
          refusals := v10,
          ranges := v11,
          rounds := i3,
          classifications := i4,
          interrupted := o
        } l.region
    if b1
    then
      rewrite.prepared_loop iter1 arena map scopes facts b v v1 i v2 v3 v4 v5
        v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o meter result
    else
      let (b2, meter1) ← budget.Meter.spend meter 1#usize
      if b2
      then
        let (result1, arena1, map1, meter2) ←
          rewrite.Rewrites.body result arena map scopes
            {
              finished := b,
              system :=
                {
                  units := v,
                  equations := v1,
                  earlier := i,
                  uses := v2,
                  signatures := v3,
                  conflicts := v4,
                  order := v5,
                  rows := v6
                },
              plans := v7,
              forms := i1,
              bundles := t,
              gates := i2,
              cycles := v8,
              answers := v9,
              refusals := v10,
              ranges := v11,
              rounds := i3,
              classifications := i4,
              interrupted := o
            } id meter1
        let arena2 ←
          rewrite.alias arena1 map1 facts
            {
              finished := b,
              system :=
                {
                  units := v,
                  equations := v1,
                  earlier := i,
                  uses := v2,
                  signatures := v3,
                  conflicts := v4,
                  order := v5,
                  rows := v6
                },
              plans := v7,
              forms := i1,
              bundles := t,
              gates := i2,
              cycles := v8,
              answers := v9,
              refusals := v10,
              ranges := v11,
              rounds := i3,
              classifications := i4,
              interrupted := o
            } id
        let b3 := core.option.Option.is_some meter2.failure
        if b3
        then ok (arena2, map1, meter2, result1)
        else
          rewrite.prepared_loop iter1 arena2 map1 scopes facts b v v1 i v2 v3
            v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o meter2 result1
      else
        ok (arena, map, meter1, { result with stopped := (some (id, none)) })
partial_fixpoint

def rewrite.prepared
  (arena : graph.Graph) (map : overlay.Map) (scopes : scope.Scopes)
  (facts : structure.Facts) (choices : signature.Selection)
  (meter : budget.Meter) (result : rewrite.Rewrites) :
  Result (graph.Graph × overlay.Map × budget.Meter × rewrite.Rewrites)
  := do
  let s := alloc.vec.Vec.deref choices.system.order
  let iter ← core.slice.Slice.iter s
  rewrite.prepared_loop iter arena map scopes facts choices.finished
    choices.system.units choices.system.equations choices.system.earlier
    choices.system.uses choices.system.signatures choices.system.conflicts
    choices.system.order choices.system.rows choices.plans choices.forms
    choices.bundles choices.gates choices.cycles choices.answers
    choices.refusals choices.ranges choices.rounds choices.classifications
    choices.interrupted meter result

def rewrite.apply
  (arena : graph.Graph) (map : overlay.Map) (scopes : scope.Scopes)
  (facts : structure.Facts) (choices : signature.Selection)
  (meter : budget.Meter) :
  Result (rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter)
  := do
  let result ← rewrite.Rewrites.empty
  if choices.finished
  then
    let b ← signature.Selection.refused choices 0#usize
    if b
    then ok (result, arena, map, meter)
    else
      let (arena1, map1, meter1, result1) ←
        rewrite.prepared arena map scopes facts choices meter result
      let b1 := core.option.Option.is_none meter1.failure
      ok ({ result1 with complete := b1 }, arena1, map1, meter1)
  else ok (result, arena, map, meter)

@[rust_loop]
def signature.bundles.Selection.form_loop
  (arena : graph.Graph) (scopes : scope.Scopes) (owner : graph.Instance)
  (plan : signature.seal.Plan) (key : catalog.Key) (seen : scope.Index Unit)
  (cursor : walk.PatternWalk) :
  Result (signature.seal.Plan × catalog.Key)
  := do
  let (o, cursor1) ← walk.PatternWalk.next cursor arena
  match o with
  | none => ok (plan, key)
  | some p =>
    match p.kind with
    | graph.PatternKind.Bind b =>
      let b1 ←
        match b.mode with
        | graph.Mode.Normal => ok false
        | graph.Mode.Collecting => ok true
        | graph.Mode.Meta => ok false
      if b1
      then
        let b2 ←
          signature.bundles.ordinary arena scopes plan.parameters owner b.name
        if b2
        then
          let i := b.name
          let (b3, seen1) ← scope.Index.insert seen i 0#usize ()
          if b3
          then
            let v ← alloc.vec.Vec.push key.symbols i
            signature.bundles.Selection.form_loop arena scopes owner plan
              { key with symbols := v } seen1 cursor1
          else
            signature.bundles.Selection.form_loop arena scopes owner plan key
              seen1 cursor1
        else
          signature.bundles.Selection.form_loop arena scopes owner plan key
            seen cursor1
      else
        signature.bundles.Selection.form_loop arena scopes owner plan key seen
          cursor1
    | graph.PatternKind.Sequence _ =>
      signature.bundles.Selection.form_loop arena scopes owner plan key seen
        cursor1
    | graph.PatternKind.List _ =>
      signature.bundles.Selection.form_loop arena scopes owner plan key seen
        cursor1
    | graph.PatternKind.Unpack _ =>
      signature.bundles.Selection.form_loop arena scopes owner plan key seen
        cursor1
    | graph.PatternKind.Number _ =>
      signature.bundles.Selection.form_loop arena scopes owner plan key seen
        cursor1
    | graph.PatternKind.Text _ =>
      signature.bundles.Selection.form_loop arena scopes owner plan key seen
        cursor1
    | graph.PatternKind.Boolean _ =>
      signature.bundles.Selection.form_loop arena scopes owner plan key seen
        cursor1
partial_fixpoint

def signature.bundles.Selection.form
  (self : signature.Selection) (arena : graph.Graph) (scopes : scope.Scopes)
  (owner : graph.Instance) (list : graph.Patterns) :
  Result (Option (catalog.Key × Bool))
  := do
  let o ← signature.System.key self.system owner
  match o with
  | none => ok none
  | some k =>
    let s := alloc.vec.Vec.deref self.plans
    let o1 ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
        signature.seal.Plan) s k
    match o1 with
    | none => ok none
    | some plan =>
      let o2 ← signature.bundles.Selection.composed self list
      match o2 with
      | none => ok none
      | some t =>
        let key ← scope.pair 0#usize list
        let seen ← scope.Index.new Unit
        let cursor ← walk.PatternWalk.start list
        let (plan1, key1) ←
          signature.bundles.Selection.form_loop arena scopes owner plan key
            seen cursor
        let i := plan1.parameters
        let o3 ← scope.Index.get self.forms i 0#usize
        match o3 with
        | none => ok (some (key1, false))
        | some own =>
          let i1 := own.shared
          let i2 := t.shared
          if i1 = i2
          then ok (some (key1, true))
          else ok (some (key1, false))

@[rust_loop]
def signature.bundles.Selection.arrange_loop
  (map : overlay.Map) (self : signature.Selection) (arena : graph.Graph)
  (scopes : scope.Scopes) (meter : budget.Meter) (table : catalog.Table Bool)
  (seen : scope.Index Unit) (walk : completion.Completion) :
  Result (signature.Selection × budget.Meter × (catalog.Table Bool))
  := do
  let (o, walk1) ← completion.Completion.next walk arena scopes map
  match o with
  | none => ok (self, meter, table)
  | some event =>
    let (b, meter1) ← budget.Meter.read meter 1#usize
    if b
    then
      match event with
      | completion.Event.Enter _ =>
        signature.bundles.Selection.arrange_loop map self arena scopes meter1
          table seen walk1
      | completion.Event.Signature _ =>
        signature.bundles.Selection.arrange_loop map self arena scopes meter1
          table seen walk1
      | completion.Event.Visit owner n =>
        let l ← scope.Scopes.level scopes owner
        let b1 ← signature.Selection.refused self l.region
        if b1
        then
          signature.bundles.Selection.arrange_loop map self arena scopes meter1
            table seen walk1
        else
          let u ← signature.System.usage self.system n
          match u.demand with
          | none =>
            signature.bundles.Selection.arrange_loop map self arena scopes
              meter1 table seen walk1
          | some d =>
            let i := d.patterns
            let (b2, seen1) ← scope.Index.insert seen owner i ()
            if b2
            then
              let o1 ←
                signature.bundles.Selection.form self arena scopes owner
                  d.patterns
              match o1 with
              | none =>
                signature.bundles.Selection.arrange_loop map self arena scopes
                  meter1 table seen1 walk1
              | some p =>
                let (key, divided) := p
                let table1 ← catalog.Table.insert table key divided
                signature.bundles.Selection.arrange_loop map self arena scopes
                  meter1 table1 seen1 walk1
            else
              signature.bundles.Selection.arrange_loop map self arena scopes
                meter1 table seen1 walk1
      | completion.Event.Slot _ _ =>
        signature.bundles.Selection.arrange_loop map self arena scopes meter1
          table seen walk1
      | completion.Event.Marker _ =>
        signature.bundles.Selection.arrange_loop map self arena scopes meter1
          table seen walk1
    else
      signature.bundles.Selection.arrange_loop map self arena scopes meter1
        table seen walk1
partial_fixpoint

def signature.bundles.Selection.arrange
  (self : signature.Selection) (arena : graph.Graph) (scopes : scope.Scopes)
  (map : overlay.Map) (meter : budget.Meter) :
  Result (signature.Selection × budget.Meter)
  := do
  let table ← catalog.Table.new Bool
  let seen ← scope.Index.new Unit
  let walk ← completion.Completion.new scopes
  let (self1, meter1, table1) ←
    signature.bundles.Selection.arrange_loop map self arena scopes meter table
      seen walk
  ok ({ self1 with bundles := table1 }, meter1)

def signature.lists.declaration
  (p : graph.Pattern) («at» : (graph.Patterns × Std.Usize)) :
  Result (Std.Usize × Std.Usize × Std.Usize)
  := do
  match p.kind with
  | graph.PatternKind.Bind b =>
    match b.record with
    | graph.Record.New => let (p1, i) := «at»
                          ok (0#usize, p1, i)
    | graph.Record.Formal ps j => ok (0#usize, ps, j)
    | graph.Record.Detected n => ok (3#usize, n, 0#usize)
    | graph.Record.Cycle i => ok (2#usize, i, 0#usize)
    | graph.Record.Adapted ps j => ok (1#usize, ps, j)
    | graph.Record.Qualified ps j => ok (7#usize, ps, j)
  | graph.PatternKind.Sequence v => ok (4#usize, v, 0#usize)
  | graph.PatternKind.List v => ok (5#usize, v, 0#usize)
  | graph.PatternKind.Unpack v => ok (6#usize, v, 0#usize)
  | graph.PatternKind.Number _ => let (p1, i) := «at»
                                  ok (8#usize, p1, i)
  | graph.PatternKind.Text _ => let (p1, i) := «at»
                                ok (8#usize, p1, i)
  | graph.PatternKind.Boolean _ => let (p1, i) := «at»
                                   ok (8#usize, p1, i)

def signature.lists.declare
  (p : graph.Pattern) («at» : (graph.Patterns × Std.Usize))
  (key : catalog.Key) :
  Result catalog.Key
  := do
  let (kind, id, i) ← signature.lists.declaration p «at»
  let v ← alloc.vec.Vec.push key.symbols kind
  let v1 ← alloc.vec.Vec.push v id
  let v2 ← alloc.vec.Vec.push v1 i
  ok { key with symbols := v2 }

def signature.lists.same_declaration
  (p : graph.Pattern) (q : graph.Pattern)
  («at» : (graph.Patterns × Std.Usize)) :
  Result Bool
  := do
  let (a, b, c) ← signature.lists.declaration p «at»
  let (x, y, z) ← signature.lists.declaration q «at»
  if a = x
  then if b = y
       then ok (c = z)
       else ok false
  else ok false

def signature.lists.mark
  (p : graph.Pattern) («at» : (graph.Patterns × Std.Usize))
  (key : catalog.Key) :
  Result catalog.Key
  := do
  let key1 ← signature.lists.declare p «at» key
  match p.kind with
  | graph.PatternKind.Bind b =>
    let v ← alloc.vec.Vec.push key1.symbols b.entry
    ok { key1 with symbols := v }
  | graph.PatternKind.Sequence _ => ok key1
  | graph.PatternKind.List _ => ok key1
  | graph.PatternKind.Unpack _ => ok key1
  | graph.PatternKind.Number _ => ok key1
  | graph.PatternKind.Text _ => ok key1
  | graph.PatternKind.Boolean _ => ok key1

@[rust_loop]
def signature.lists.bound_loop
  (arena : graph.Graph) (scopes : scope.Scopes) (eq : signature.Equation)
  (own : scope.Index Unit) (list : graph.Patterns) («end» : Std.Usize)
  (names : alloc.vec.Vec graph.Name) (seen : scope.Index Unit) (within : Bool)
  (patterns : walk.PatternWalk) :
  Result (alloc.vec.Vec graph.Name)
  := do
  let (o, patterns1) ← walk.PatternWalk.located patterns arena
  match o with
  | none => ok names
  | some t =>
    let («at», i, p) := t
    let (within1, patterns2) ←
      if «at» = list
      then
        do
        let b ← if i >= «end»
                  then ok false
                  else ok within
        ok (b, patterns1)
      else ok (within, patterns1)
    if within1
    then
      match p.kind with
      | graph.PatternKind.Bind b =>
        let i1 := b.name
        let o1 ← scope.Index.get own i1 0#usize
        let b1 := core.option.Option.is_some o1
        if b1
        then
          let (b2, seen1) ← scope.Index.insert seen i1 0#usize ()
          if b2
          then
            let names1 ← alloc.vec.Vec.push names b.name
            signature.lists.bound_loop arena scopes eq own list «end» names1
              seen1 within1 patterns2
          else
            signature.lists.bound_loop arena scopes eq own list «end» names
              seen1 within1 patterns2
        else
          let o2 ← signature.System.forwardable scopes eq.owner b.name
          let b2 := core.option.Option.is_some o2
          if b2
          then
            let (b3, seen1) ← scope.Index.insert seen i1 0#usize ()
            if b3
            then
              let names1 ← alloc.vec.Vec.push names b.name
              signature.lists.bound_loop arena scopes eq own list «end»
                names1 seen1 within1 patterns2
            else
              signature.lists.bound_loop arena scopes eq own list «end» names
                seen1 within1 patterns2
          else
            signature.lists.bound_loop arena scopes eq own list «end» names
              seen within1 patterns2
      | graph.PatternKind.Sequence _ =>
        signature.lists.bound_loop arena scopes eq own list «end» names seen
          within1 patterns2
      | graph.PatternKind.List _ =>
        signature.lists.bound_loop arena scopes eq own list «end» names seen
          within1 patterns2
      | graph.PatternKind.Unpack _ =>
        signature.lists.bound_loop arena scopes eq own list «end» names seen
          within1 patterns2
      | graph.PatternKind.Number _ =>
        signature.lists.bound_loop arena scopes eq own list «end» names seen
          within1 patterns2
      | graph.PatternKind.Text _ =>
        signature.lists.bound_loop arena scopes eq own list «end» names seen
          within1 patterns2
      | graph.PatternKind.Boolean _ =>
        signature.lists.bound_loop arena scopes eq own list «end» names seen
          within1 patterns2
    else
      signature.lists.bound_loop arena scopes eq own list «end» names seen
        within1 patterns2
partial_fixpoint

def signature.lists.bound
  (arena : graph.Graph) (scopes : scope.Scopes) (eq : signature.Equation)
  (own : scope.Index Unit) (list : graph.Patterns) («end» : Std.Usize) :
  Result (alloc.vec.Vec graph.Name)
  := do
  let seen ← scope.Index.new Unit
  let patterns ← walk.PatternWalk.start list
  signature.lists.bound_loop arena scopes eq own list «end»
    (alloc.vec.Vec.new graph.Name) seen true patterns

@[rust_loop]
def signature.lists.Lists.flat_loop
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter
  graph.Pattern)) (list : graph.Patterns) (key : catalog.Key) :
  Result catalog.Key
  := do
  let (o, iter1) ←
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter graph.Pattern) iter
  match o with
  | none => ok key
  | some p =>
    let (i, p1) := p
    let key1 ← signature.lists.mark p1 (list, i) key
    signature.lists.Lists.flat_loop iter1 list key1
partial_fixpoint

def signature.lists.Lists.flat
  (self : signature.lists.Lists) (arena : graph.Graph) (list : graph.Patterns)
  :
  Result (graph.Patterns × signature.lists.Lists)
  := do
  let key ← catalog.Key.new
  let s ← graph.Graph.items arena list
  let i ← core.slice.Slice.iter s
  let iter ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter graph.Pattern) i
  let key1 ← signature.lists.Lists.flat_loop iter list key
  let o ← catalog.Table.get self.contents key1
  match o with
  | none =>
    let t ← catalog.Table.insert self.contents key1 list
    let (_, i1) ←
      scope.Index.insert self.forms list 0#usize
        ({ head := 0#usize, shared := list } : signature.lists.Form)
    ok (list, { self with forms := i1, contents := t })
  | some known => ok (known, self)

def signature.lists.Lists.remaining
  (self : signature.lists.Lists) (arena : graph.Graph) (list : graph.Patterns)
  :
  Result ((Option graph.Patterns) × signature.lists.Lists)
  := do
  let s ← graph.Graph.items arena list
  let b ← core.slice.Slice.is_empty s
  if b
  then ok (none, self)
  else
    let (p, self1) ← signature.lists.Lists.flat self arena list
    ok (some p, self1)

def signature.lists.Lists.tail
  (self : signature.lists.Lists) (arena : graph.Graph) (scopes : scope.Scopes)
  (lifts : Slice signature.lists.Lift) :
  Result ((Option (graph.Patterns × signature.lists.Form)) ×
    signature.lists.Lists × graph.Graph)
  := do
  let i := Slice.len lifts
  if i = 1#usize
  then
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
        signature.lists.Lift) lifts 0#usize
    match o with
    | none =>
      let key ← catalog.Key.new
      let iter ←
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          lifts
      let (key1, lists) ←
        signature.lists.Lists.tail_loop0 iter key (alloc.vec.Vec.new
          graph.Patterns)
      let o1 ← catalog.Table.get self.merged key1
      let (i1, t, t1, t2, t3, t4, arena1, found) ←
        match o1 with
        | none =>
          do
          let s := alloc.vec.Vec.deref lists
          let i2 ← scope.Index.new Unit
          let (list, arena2) ← signature.shapes.merged arena scopes s i2
          let (tail, self1) ←
            signature.lists.Lists.remaining self arena2 list
          let t5 ← catalog.Table.insert self1.merged key1 tail
          ok (self1.forms, self1.contents, t5, self1.parts, self1.views,
            self1.facts, arena2, tail)
        | some known =>
          ok (self.forms, self.contents, self.merged, self.parts, self.views,
            self.facts, arena, known)
      match found with
      | none =>
        ok (none,
          {
            forms := i1,
            contents := t,
            merged := t1,
            parts := t2,
            views := t3,
            facts := t4
          }, arena1)
      | some shared =>
        ok (some (shared, { head := 0#usize, shared }),
          {
            forms := i1,
            contents := t,
            merged := t1,
            parts := t2,
            views := t3,
            facts := t4
          }, arena1)
    | some «only» =>
      let i1 := «only».list
      let o1 ← scope.Index.get self.forms i1 0#usize
      match o1 with
      | none =>
        let key ← catalog.Key.new
        let iter ←
          SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
            lifts
        let (key1, lists) ←
          signature.lists.Lists.tail_loop1 iter key (alloc.vec.Vec.new
            graph.Patterns)
        let o2 ← catalog.Table.get self.merged key1
        let (i2, t, t1, t2, t3, t4, arena1, found) ←
          match o2 with
          | none =>
            do
            let s := alloc.vec.Vec.deref lists
            let i3 ← scope.Index.new Unit
            let (list, arena2) ← signature.shapes.merged arena scopes s i3
            let (tail, self1) ←
              signature.lists.Lists.remaining self arena2 list
            let t5 ← catalog.Table.insert self1.merged key1 tail
            ok (self1.forms, self1.contents, t5, self1.parts, self1.views,
              self1.facts, arena2, tail)
          | some known =>
            ok (self.forms, self.contents, self.merged, self.parts, self.views,
              self.facts, arena, known)
        match found with
        | none =>
          ok (none,
            {
              forms := i2,
              contents := t,
              merged := t1,
              parts := t2,
              views := t3,
              facts := t4
            }, arena1)
        | some shared =>
          ok (some (shared, { head := 0#usize, shared }),
            {
              forms := i2,
              contents := t,
              merged := t1,
              parts := t2,
              views := t3,
              facts := t4
            }, arena1)
      | some form => ok (some («only».list, form), self, arena)
  else
    let key ← catalog.Key.new
    let iter ←
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
        lifts
    let (key1, lists) ←
      signature.lists.Lists.tail_loop2 iter key (alloc.vec.Vec.new
        graph.Patterns)
    let o ← catalog.Table.get self.merged key1
    let (i1, t, t1, t2, t3, t4, arena1, found) ←
      match o with
      | none =>
        do
        let s := alloc.vec.Vec.deref lists
        let i2 ← scope.Index.new Unit
        let (list, arena2) ← signature.shapes.merged arena scopes s i2
        let (tail, self1) ← signature.lists.Lists.remaining self arena2 list
        let t5 ← catalog.Table.insert self1.merged key1 tail
        ok (self1.forms, self1.contents, t5, self1.parts, self1.views,
          self1.facts, arena2, tail)
      | some known =>
        ok (self.forms, self.contents, self.merged, self.parts, self.views,
          self.facts, arena, known)
    match found with
    | none =>
      ok (none,
        {
          forms := i1,
          contents := t,
          merged := t1,
          parts := t2,
          views := t3,
          facts := t4
        }, arena1)
    | some shared =>
      ok (some (shared, { head := 0#usize, shared }),
        {
          forms := i1,
          contents := t,
          merged := t1,
          parts := t2,
          views := t3,
          facts := t4
        }, arena1)

def signature.lists.Lists.part
  (self : signature.lists.Lists) (arena : graph.Graph) (scopes : scope.Scopes)
  (list : graph.Patterns) (names : Slice graph.Name) :
  Result ((Option graph.Patterns) × signature.lists.Lists × graph.Graph)
  := do
  let b ← core.slice.Slice.is_empty names
  if b
  then ok (some list, self, arena)
  else
    let key ← catalog.Key.new
    let v ← alloc.vec.Vec.push key.symbols list
    let iter ←
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
        names
    let v1 ← signature.lists.Lists.part_loop iter v
    let o ← catalog.Table.get self.parts { key with symbols := v1 }
    match o with
    | none =>
      let s ← lift (Array.to_slice (Array.make 1#usize [ list ]))
      let i ← signature.lists.excluding names
      let (rest, arena1) ← signature.shapes.merged arena scopes s i
      let (part, self1) ← signature.lists.Lists.remaining self arena1 rest
      let t ←
        catalog.Table.insert self1.parts { key with symbols := v1 } part
      ok (part, { self1 with parts := t }, arena1)
    | some known => ok (known, self, arena)

def signature.lists.Lists.compose
  (self : signature.lists.Lists) (arena : graph.Graph) (scopes : scope.Scopes)
  (eq : signature.Equation) (lifts : Slice signature.lists.Lift) :
  Result (graph.Patterns × signature.lists.Lists × graph.Graph)
  := do
  let (o, self1, arena1) ← signature.lists.Lists.tail self arena scopes lifts
  match o with
  | none => ok (eq.own, self1, arena1)
  | some p =>
    let (tail, form) := p
    let own ← signature.shapes.names arena1 eq.own
    let ahead ← signature.lists.bound arena1 scopes eq own tail form.head
    let s ← graph.Graph.items arena1 form.shared
    let width := Slice.len s
    let within ← signature.lists.bound arena1 scopes eq own form.shared width
    let items ← signature.shapes.copy_own arena1 eq.own
    let b ← alloc.vec.Vec.is_empty items
    if b
    then
      let b1 ← alloc.vec.Vec.is_empty ahead
      if b1
      then
        let b2 ← alloc.vec.Vec.is_empty within
        if b2
        then ok (tail, self1, arena1)
        else
          let «local» ← signature.lists.before arena1 tail form.head
          let (arena2, local1) ←
            if b1
            then ok (arena1, «local»)
            else
              do
              let (list, arena3) ← graph.Graph.signature arena1 «local»
              let s1 ← lift (Array.to_slice (Array.make 1#usize [ list ]))
              let s2 := alloc.vec.Vec.deref ahead
              let i ← signature.lists.excluding s2
              let (kept, arena4) ← signature.shapes.merged arena3 scopes s1 i
              let local2 ← signature.shapes.copy_own arena4 kept
              ok (arena4, local2)
          let s1 := alloc.vec.Vec.deref local1
          let iter ← core.slice.Slice.iter s1
          let items1 ← signature.lists.Lists.compose_loop0 iter items
          let head := alloc.vec.Vec.len items1
          let s2 := alloc.vec.Vec.deref within
          let (o1, self2, arena3) ←
            signature.lists.Lists.part self1 arena2 scopes form.shared s2
          match o1 with
          | none =>
            let b3 ← alloc.vec.Vec.is_empty local1
            if b3
            then ok (eq.own, self2, arena3)
            else
              let (list, arena4) ← graph.Graph.signature arena3 items1
              let (tail1, self3) ←
                signature.lists.Lists.flat self2 arena4 list
              ok (tail1, self3, arena4)
          | some shared =>
            if head = 0#usize
            then ok (shared, self2, arena3)
            else
              let s3 ← graph.Graph.items arena3 shared
              let iter1 ←
                SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
                  s3
              let items2 ← signature.lists.Lists.compose_loop1 iter1 items1
              let (list, arena4) ← graph.Graph.signature arena3 items2
              let (_, i) ←
                scope.Index.insert self2.forms list 0#usize ({ head, shared } :
                  signature.lists.Form)
              ok (list, { self2 with forms := i }, arena4)
      else
        let «local» ← signature.lists.before arena1 tail form.head
        let (arena2, local1) ←
          if b1
          then ok (arena1, «local»)
          else
            do
            let (list, arena3) ← graph.Graph.signature arena1 «local»
            let s1 ← lift (Array.to_slice (Array.make 1#usize [ list ]))
            let s2 := alloc.vec.Vec.deref ahead
            let i ← signature.lists.excluding s2
            let (kept, arena4) ← signature.shapes.merged arena3 scopes s1 i
            let local2 ← signature.shapes.copy_own arena4 kept
            ok (arena4, local2)
        let s1 := alloc.vec.Vec.deref local1
        let iter ← core.slice.Slice.iter s1
        let items1 ← signature.lists.Lists.compose_loop2 iter items
        let head := alloc.vec.Vec.len items1
        let s2 := alloc.vec.Vec.deref within
        let (o1, self2, arena3) ←
          signature.lists.Lists.part self1 arena2 scopes form.shared s2
        match o1 with
        | none =>
          let b2 ← alloc.vec.Vec.is_empty local1
          if b2
          then ok (eq.own, self2, arena3)
          else
            let (list, arena4) ← graph.Graph.signature arena3 items1
            let (tail1, self3) ← signature.lists.Lists.flat self2 arena4 list
            ok (tail1, self3, arena4)
        | some shared =>
          if head = 0#usize
          then ok (shared, self2, arena3)
          else
            let s3 ← graph.Graph.items arena3 shared
            let iter1 ←
              SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
                s3
            let items2 ← signature.lists.Lists.compose_loop3 iter1 items1
            let (list, arena4) ← graph.Graph.signature arena3 items2
            let (_, i) ←
              scope.Index.insert self2.forms list 0#usize ({ head, shared } :
                signature.lists.Form)
            ok (list, { self2 with forms := i }, arena4)
    else
      let «local» ← signature.lists.before arena1 tail form.head
      let b1 ← alloc.vec.Vec.is_empty ahead
      let (arena2, local1) ←
        if b1
        then ok (arena1, «local»)
        else
          do
          let (list, arena3) ← graph.Graph.signature arena1 «local»
          let s1 ← lift (Array.to_slice (Array.make 1#usize [ list ]))
          let s2 := alloc.vec.Vec.deref ahead
          let i ← signature.lists.excluding s2
          let (kept, arena4) ← signature.shapes.merged arena3 scopes s1 i
          let local2 ← signature.shapes.copy_own arena4 kept
          ok (arena4, local2)
      let s1 := alloc.vec.Vec.deref local1
      let iter ← core.slice.Slice.iter s1
      let items1 ← signature.lists.Lists.compose_loop4 iter items
      let head := alloc.vec.Vec.len items1
      let s2 := alloc.vec.Vec.deref within
      let (o1, self2, arena3) ←
        signature.lists.Lists.part self1 arena2 scopes form.shared s2
      match o1 with
      | none =>
        let b2 ← alloc.vec.Vec.is_empty local1
        if b2
        then ok (eq.own, self2, arena3)
        else
          let (list, arena4) ← graph.Graph.signature arena3 items1
          let (tail1, self3) ← signature.lists.Lists.flat self2 arena4 list
          ok (tail1, self3, arena4)
      | some shared =>
        if head = 0#usize
        then ok (shared, self2, arena3)
        else
          let s3 ← graph.Graph.items arena3 shared
          let iter1 ←
            SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
              s3
          let items2 ← signature.lists.Lists.compose_loop5 iter1 items1
          let (list, arena4) ← graph.Graph.signature arena3 items2
          let (_, i) ←
            scope.Index.insert self2.forms list 0#usize ({ head, shared } :
              signature.lists.Form)
          ok (list, { self2 with forms := i }, arena4)

def signature.lists.Lists.complete
  (self : signature.lists.Lists) (arena : graph.Graph) (scopes : scope.Scopes)
  (eq : signature.Equation) (lifts : Slice signature.lists.Lift)
  (meter : budget.Meter) :
  Result (signature.Answer × signature.lists.Lists × graph.Graph ×
    budget.Meter)
  := do
  let i := eq.owner
  let i1 := eq.own
  let key ← scope.pair i i1
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      lifts
  let key1 ← signature.lists.Lists.complete_loop iter key
  let o ← catalog.Table.get self.facts key1
  match o with
  | none =>
    let (list, self1, arena1) ←
      signature.lists.Lists.compose self arena scopes eq lifts
    let (self2, arena2, list1) ←
      if list != i1
      then ok (self1, arena1, list)
      else
        do
        let s ← graph.Graph.items arena1 list
        let b ← core.slice.Slice.is_empty s
        let (g, p) ←
          if b
          then ok (arena1, list)
          else
            do
            let own ← signature.shapes.copy_own arena1 list
            let (list2, arena3) ← graph.Graph.signature arena1 own
            ok (arena3, list2)
        ok (self1, g, p)
    let fact ← signature.shapes.answer arena2 list1
    let (self3, arena3, fact1) ←
      if list != i1
      then
        do
        let o1 ← signature.shapes.violation arena2 list1
        let b := core.option.Option.is_some o1
        let (l, g, p, b1) ←
          if b
          then
            do
            let (valid, arena4) ← signature.shapes.recovered arena2 list1
            let (p1, self4) ← signature.lists.Lists.flat self2 arena4 valid
            let b2 ← signature.shapes.requires arena4 p1
            ok (self4, arena4, p1, b2)
          else ok (self2, arena2, fact.patterns, fact.requires)
        ok (l, g,
          {
            fact
              with
              patterns := p, violation := o1, lifted := true, requires := b1
          })
      else ok (self2, arena2, fact)
    let s ← graph.Graph.items arena3 fact1.patterns
    let i2 := Slice.len s
    let i3 ← lift (core.num.Usize.saturating_add i2 1#usize)
    let (b, meter1) ← budget.Meter.allocate meter i3
    if b
    then
      let t ← catalog.Table.insert self3.facts key1 fact1
      ok (fact1, { self3 with facts := t }, arena3, meter1)
    else ok (fact1, self3, arena3, meter1)
  | some known => ok (known, self, arena, meter)

def signature.origins.Address.read
  (self : signature.origins.Address) (arena : graph.Graph) :
  Result graph.Pattern
  := do
  let (p, i) := self
  let s ← graph.Graph.items arena p
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice graph.Pattern)
      s i
  match o with
  | none => fail panic
  | some p1 =>
    match p1.kind with
    | graph.PatternKind.Bind b =>
      let b1 ←
        match b.record with
        | graph.Record.New => ok true
        | graph.Record.Formal _ _ => ok false
        | graph.Record.Detected _ => ok false
        | graph.Record.Cycle _ => ok false
        | graph.Record.Adapted _ _ => ok false
        | graph.Record.Qualified _ _ => ok false
      if b1
      then
        ok
          {
            p1
              with
              kind :=
                (graph.PatternKind.Bind
                  { b with record := (graph.Record.Formal p i) })
          }
      else ok p1
    | graph.PatternKind.Sequence _ => ok p1
    | graph.PatternKind.List _ => ok p1
    | graph.PatternKind.Unpack _ => ok p1
    | graph.PatternKind.Number _ => ok p1
    | graph.PatternKind.Text _ => ok p1
    | graph.PatternKind.Boolean _ => ok p1

def signature.origins.root_key
  (root : signature.origins.Root) : Result catalog.Key := do
  let key ← catalog.Key.new
  match root.parameter.origin with
  | none =>
    match root.parameter.kind with
    | graph.PatternKind.Bind b =>
      let r ←
        match b.original with
        | none => ok b.record
        | some origin => ok origin
      match r with
      | graph.Record.New =>
        let v ← alloc.vec.Vec.push key.symbols 1#usize
        let v1 ← alloc.vec.Vec.push v 0#usize
        let v2 ← alloc.vec.Vec.push v1 0#usize
        ok { key with symbols := v2 }
      | graph.Record.Formal list i =>
        let v ← alloc.vec.Vec.push key.symbols 1#usize
        let v1 ← alloc.vec.Vec.push v list
        let v2 ← alloc.vec.Vec.push v1 i
        ok { key with symbols := v2 }
      | graph.Record.Detected n =>
        let v ← alloc.vec.Vec.push key.symbols 2#usize
        let v1 ← alloc.vec.Vec.push v n
        ok { key with symbols := v1 }
      | graph.Record.Cycle i =>
        let v ← alloc.vec.Vec.push key.symbols 3#usize
        let v1 ← alloc.vec.Vec.push v i
        ok { key with symbols := v1 }
      | graph.Record.Adapted list i =>
        let v ← alloc.vec.Vec.push key.symbols 1#usize
        let v1 ← alloc.vec.Vec.push v list
        let v2 ← alloc.vec.Vec.push v1 i
        ok { key with symbols := v2 }
      | graph.Record.Qualified list i =>
        let v ← alloc.vec.Vec.push key.symbols 4#usize
        let v1 ← alloc.vec.Vec.push v list
        let v2 ← alloc.vec.Vec.push v1 i
        ok { key with symbols := v2 }
    | graph.PatternKind.Sequence _ =>
      let v ← alloc.vec.Vec.push key.symbols 5#usize
      let v1 ← alloc.vec.Vec.push v 0#usize
      let v2 ← alloc.vec.Vec.push v1 0#usize
      ok { key with symbols := v2 }
    | graph.PatternKind.List _ =>
      let v ← alloc.vec.Vec.push key.symbols 5#usize
      let v1 ← alloc.vec.Vec.push v 0#usize
      let v2 ← alloc.vec.Vec.push v1 0#usize
      ok { key with symbols := v2 }
    | graph.PatternKind.Unpack _ =>
      let v ← alloc.vec.Vec.push key.symbols 5#usize
      let v1 ← alloc.vec.Vec.push v 0#usize
      let v2 ← alloc.vec.Vec.push v1 0#usize
      ok { key with symbols := v2 }
    | graph.PatternKind.Number _ =>
      let v ← alloc.vec.Vec.push key.symbols 5#usize
      let v1 ← alloc.vec.Vec.push v 0#usize
      let v2 ← alloc.vec.Vec.push v1 0#usize
      ok { key with symbols := v2 }
    | graph.PatternKind.Text _ =>
      let v ← alloc.vec.Vec.push key.symbols 5#usize
      let v1 ← alloc.vec.Vec.push v 0#usize
      let v2 ← alloc.vec.Vec.push v1 0#usize
      ok { key with symbols := v2 }
    | graph.PatternKind.Boolean _ =>
      let v ← alloc.vec.Vec.push key.symbols 5#usize
      let v1 ← alloc.vec.Vec.push v 0#usize
      let v2 ← alloc.vec.Vec.push v1 0#usize
      ok { key with symbols := v2 }
  | some s =>
    let v ← alloc.vec.Vec.push key.symbols 0#usize
    let i := s.unit
    let v1 ← alloc.vec.Vec.push v i
    let i1 := s.span.start
    let v2 ← alloc.vec.Vec.push v1 i1
    let i2 := s.span.end
    let v3 ← alloc.vec.Vec.push v2 i2
    ok { key with symbols := v3 }

def signature.origins.Roots.add
  (self : signature.origins.Roots) (root : signature.origins.Root)
  (meter : budget.Meter) :
  Result (signature.origins.Roots × budget.Meter)
  := do
  let (b, meter1) ← budget.Meter.spend meter 1#usize
  if b
  then
    let k ← signature.origins.root_key root
    let ((_, b1), c) ← catalog.Catalog.intern self.seen k
    if b1
    then
      let v ← alloc.vec.Vec.push self.items root
      ok ({ seen := c, items := v }, meter1)
    else ok ({ self with seen := c }, meter1)
  else ok (self, meter1)

@[rust_loop]
def signature.origins.Roots.expand_loop
  (iter : core.slice.iter.Iter signature.origins.Root)
  (self : signature.origins.Roots) (meter : budget.Meter) :
  Result (signature.origins.Roots × budget.Meter)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (self, meter)
  | some leaf =>
    let (self1, meter1) ← signature.origins.Roots.add self leaf meter
    signature.origins.Roots.expand_loop iter1 self1 meter1
partial_fixpoint

def signature.origins.Roots.expand
  (self : signature.origins.Roots) (root : signature.origins.Root)
  (previous : Slice signature.origins.Cycle) (meter : budget.Meter) :
  Result (signature.origins.Roots × budget.Meter)
  := do
  match root.parameter.kind with
  | graph.PatternKind.Bind b =>
    let origin ← match b.original with
                   | none => ok b.record
                   | some r => ok r
    match origin with
    | graph.Record.New => signature.origins.Roots.add self root meter
    | graph.Record.Formal _ _ => signature.origins.Roots.add self root meter
    | graph.Record.Detected _ => signature.origins.Roots.add self root meter
    | graph.Record.Cycle index =>
      let o ←
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
          signature.origins.Cycle) previous index
      match o with
      | none => signature.origins.Roots.add self root meter
      | some cycle =>
        let s := alloc.vec.Vec.deref cycle.roots
        let iter ← core.slice.Slice.iter s
        signature.origins.Roots.expand_loop iter self meter
    | graph.Record.Adapted _ _ => signature.origins.Roots.add self root meter
    | graph.Record.Qualified _ _ => signature.origins.Roots.add self root meter
  | graph.PatternKind.Sequence _ => signature.origins.Roots.add self root meter
  | graph.PatternKind.List _ => signature.origins.Roots.add self root meter
  | graph.PatternKind.Unpack _ => signature.origins.Roots.add self root meter
  | graph.PatternKind.Number _ => signature.origins.Roots.add self root meter
  | graph.PatternKind.Text _ => signature.origins.Roots.add self root meter
  | graph.PatternKind.Boolean _ => signature.origins.Roots.add self root meter

def signature.origins.leaf
  (settled : graph.Pattern) (origin : graph.Pattern)
  («at» : signature.origins.Address) (token : graph.Patterns)
  (known : catalog.Table graph.Pattern) :
  Result ((Option graph.Pattern) × (catalog.Table graph.Pattern))
  := do
  let (p, i) := «at»
  let b ← signature.lists.same_declaration settled origin (p, i)
  if b
  then ok (none, known)
  else
    match settled.kind with
    | graph.PatternKind.Bind old =>
      match origin.kind with
      | graph.PatternKind.Bind b1 =>
        let key ← catalog.Key.new
        let key1 ← signature.lists.declare origin (p, i) key
        let i1 ← signature.origins.tag old.mode
        let v ← alloc.vec.Vec.push key1.symbols i1
        let o ← catalog.Table.get known { key1 with symbols := v }
        match o with
        | none =>
          let b2 ← signature.shapes.same_mode b1.mode old.mode
          let (r, o1, m, o2) ←
            if b2
            then ok (b1.record, b1.original, b1.mode, b1.marker)
            else
              do
              let b3 := core.option.Option.is_none b1.original
              let o3 ← if b3
                         then ok (some b1.record)
                         else ok b1.original
              let i2 ← catalog.Table.len known
              let b4 ←
                match old.mode with
                | graph.Mode.Normal => ok false
                | graph.Mode.Collecting => ok true
                | graph.Mode.Meta => ok false
              let o4 ← if b4
                         then ok b1.marker
                         else ok none
              ok (graph.Record.Adapted token i2, o3, old.mode, o4)
          let known1 ←
            catalog.Table.insert known { key1 with symbols := v }
              {
                origin
                  with
                  kind :=
                    (graph.PatternKind.Bind
                      {
                        b1
                          with
                          record := r,
                          original := o1,
                          mode := m,
                          marker := o2,
                          entry := token
                      })
              }
          ok (some
            {
              origin
                with
                kind :=
                  (graph.PatternKind.Bind
                    {
                      b1
                        with
                        record := r,
                        original := o1,
                        mode := m,
                        marker := o2,
                        entry := token
                    })
            }, known1)
        | some _ => ok (o, known)
      | graph.PatternKind.Sequence _ => ok (none, known)
      | graph.PatternKind.List _ => ok (none, known)
      | graph.PatternKind.Unpack _ => ok (none, known)
      | graph.PatternKind.Number _ => ok (none, known)
      | graph.PatternKind.Text _ => ok (none, known)
      | graph.PatternKind.Boolean _ => ok (none, known)
    | graph.PatternKind.Sequence _ => ok (none, known)
    | graph.PatternKind.List _ => ok (none, known)
    | graph.PatternKind.Unpack _ => ok (none, known)
    | graph.PatternKind.Number _ => ok (none, known)
    | graph.PatternKind.Text _ => ok (none, known)
    | graph.PatternKind.Boolean _ => ok (none, known)

@[rust_loop]
def signature.origins.Component.add_loop1
  (arena : graph.Graph) (i : scope.Index Std.Usize)
  (v : alloc.vec.Vec signature.origins.Vertex)
  (dir : signature.origins.Directory) (meter : budget.Meter)
  (k : signature.Key) (own : graph.Patterns) (position : Std.Usize)
  (work : walk.PatternWalk) :
  Result ((scope.Index Std.Usize) × (alloc.vec.Vec signature.origins.Vertex)
    × budget.Meter)
  := do
  let (o, work1) ← walk.PatternWalk.located work arena
  match o with
  | none => ok (i, v, meter)
  | some t =>
    let (list, i1, p) := t
    match p.kind with
    | graph.PatternKind.Bind b =>
      let o1 ← signature.origins.Directory.lookup dir own b.name
      let b1 := core.option.Option.is_none o1
      if b1
      then
        let i2 := b.name
        let o2 ← scope.Index.get i k i2
        let b2 := core.option.Option.is_none o2
        if b2
        then
          let (b3, meter1) ← budget.Meter.allocate meter 1#usize
          if b3
          then
            let i3 := alloc.vec.Vec.len v
            let (_, i4) ← scope.Index.insert i k i2 i3
            let v1 ←
              alloc.vec.Vec.push v
                ({
                   «at» := (list, i1),
                   member := position,
                   equation := k,
                   «name» := b.name,
                   edges := (alloc.vec.Vec.new signature.origins.Edge),
                   resolved := none
                 } : signature.origins.Vertex)
            signature.origins.Component.add_loop1 arena i4 v1 dir meter1 k own
              position work1
          else
            signature.origins.Component.add_loop1 arena i v dir meter1 k own
              position work1
        else
          signature.origins.Component.add_loop1 arena i v dir meter k own
            position work1
      else
        signature.origins.Component.add_loop1 arena i v dir meter k own
          position work1
    | graph.PatternKind.Sequence _ =>
      signature.origins.Component.add_loop1 arena i v dir meter k own position
        work1
    | graph.PatternKind.List _ =>
      signature.origins.Component.add_loop1 arena i v dir meter k own position
        work1
    | graph.PatternKind.Unpack _ =>
      signature.origins.Component.add_loop1 arena i v dir meter k own position
        work1
    | graph.PatternKind.Number _ =>
      signature.origins.Component.add_loop1 arena i v dir meter k own position
        work1
    | graph.PatternKind.Text _ =>
      signature.origins.Component.add_loop1 arena i v dir meter k own position
        work1
    | graph.PatternKind.Boolean _ =>
      signature.origins.Component.add_loop1 arena i v dir meter k own position
        work1
partial_fixpoint

def signature.origins.Component.add
  (self : signature.origins.Component) (arena : graph.Graph)
  (dir : signature.origins.Directory)
  (member : (signature.Key × graph.Patterns × signature.Answer))
  (lifts : alloc.vec.Vec signature.lists.Lift) (meter : budget.Meter) :
  Result (signature.origins.Component × signature.origins.Directory ×
    budget.Meter)
  := do
  let (k, own, answer) := member
  let position := alloc.vec.Vec.len self.lifts
  let (dir1, meter1) ← signature.origins.Directory.visit dir arena own meter
  let s := alloc.vec.Vec.deref lifts
  let iter ← core.slice.Slice.iter s
  let (dir2, meter2) ←
    signature.origins.Component.add_loop0 iter arena dir1 meter1
  let v ← alloc.vec.Vec.push self.lifts lifts
  if answer.lifted
  then
    let work ← walk.PatternWalk.start answer.patterns
    let (i, v1, meter3) ←
      signature.origins.Component.add_loop1 arena self.addresses self.nodes
        dir2 meter2 k own position work
    ok ({ addresses := i, nodes := v1, lifts := v }, dir2, meter3)
  else ok ({ self with lifts := v }, dir2, meter2)

@[rust_loop]
def signature.origins.Component.providers_loop
  (iter : core.slice.iter.Iter signature.lists.Lift)
  (i : scope.Index Std.Usize) (arena : graph.Graph)
  (dir : signature.origins.Directory) (system : signature.System)
  (meter : budget.Meter) (edges : alloc.vec.Vec signature.origins.Edge)
  («name» : graph.Name) :
  Result ((alloc.vec.Vec signature.origins.Edge) × budget.Meter)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (edges, meter)
  | some d =>
    let (b, meter1) ← budget.Meter.read meter 1#usize
    if b
    then
      let o1 ← signature.origins.Directory.lookup dir d.list «name»
      match o1 with
      | none =>
        signature.origins.Component.providers_loop iter1 i arena dir system
          meter1 edges «name»
      | some «at» =>
        let o2 ← signature.System.key system d.callee
        match o2 with
        | none =>
          let p ← signature.origins.Address.read «at» arena
          let edges1 ←
            alloc.vec.Vec.push edges (signature.origins.Edge.Leaf
              { provider := d.callee, parameter := p })
          signature.origins.Component.providers_loop iter1 i arena dir system
            meter1 edges1 «name»
        | some other =>
          let o3 ← scope.Index.get i other «name»
          match o3 with
          | none =>
            let p ← signature.origins.Address.read «at» arena
            let edges1 ←
              alloc.vec.Vec.push edges (signature.origins.Edge.Leaf
                { provider := d.callee, parameter := p })
            signature.origins.Component.providers_loop iter1 i arena dir system
              meter1 edges1 «name»
          | some vertex =>
            let edges1 ←
              alloc.vec.Vec.push edges (signature.origins.Edge.Via vertex)
            signature.origins.Component.providers_loop iter1 i arena dir system
              meter1 edges1 «name»
    else
      signature.origins.Component.providers_loop iter1 i arena dir system
        meter1 edges «name»
partial_fixpoint

def signature.origins.Component.providers
  (self : signature.origins.Component) (arena : graph.Graph)
  (dir : signature.origins.Directory) (system : signature.System)
  (index : Std.Usize) (meter : budget.Meter) :
  Result ((alloc.vec.Vec signature.origins.Edge) × budget.Meter)
  := do
  let v ← signature.origins.Component.at self index
  let s := alloc.vec.Vec.deref self.lifts
  let v1 ← signature.origins.Component.at self index
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      signature.lists.Lift)) s v1.member
  match o with
  | none => fail panic
  | some lifts =>
    let s1 := alloc.vec.Vec.deref lifts
    let iter ← core.slice.Slice.iter s1
    signature.origins.Component.providers_loop iter self.addresses arena dir
      system meter (alloc.vec.Vec.new signature.origins.Edge) v.name

@[rust_loop]
def signature.origins.Component.link_loop
  (self : signature.origins.Component) (arena : graph.Graph)
  (dir : signature.origins.Directory) (system : signature.System)
  (meter : budget.Meter) (i : Std.Usize) :
  Result ((scope.Index Std.Usize) × (alloc.vec.Vec signature.origins.Vertex)
    × (alloc.vec.Vec (alloc.vec.Vec signature.lists.Lift)) × budget.Meter)
  := do
  let i1 := alloc.vec.Vec.len self.nodes
  if i < i1
  then
    let b := core.option.Option.is_none meter.failure
    if b
    then
      let (edges, meter1) ←
        signature.origins.Component.providers self arena dir system i meter
      let i2 := alloc.vec.Vec.len edges
      let (b1, meter2) ← budget.Meter.allocate meter1 i2
      let (v, meter3) ←
        if b1
        then
          do
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.nodes)
          let (o, get_mut_back) ←
            core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
              signature.origins.Vertex) s i
          let v1 ←
            match o with
            | none => let s1 := get_mut_back none
                      ok (deref_mut_back s1)
            | some vertex =>
              let s1 := get_mut_back (some { vertex with edges })
              ok (deref_mut_back s1)
          ok (v1, meter2)
        else ok (self.nodes, meter2)
      let i3 ← lift (core.num.Usize.saturating_add i 1#usize)
      signature.origins.Component.link_loop { self with nodes := v } arena dir
        system meter3 i3
    else ok (self.addresses, self.nodes, self.lifts, meter)
  else ok (self.addresses, self.nodes, self.lifts, meter)
partial_fixpoint

def signature.origins.Component.link
  (self : signature.origins.Component) (arena : graph.Graph)
  (dir : signature.origins.Directory) (system : signature.System)
  (meter : budget.Meter) :
  Result (signature.origins.Component × budget.Meter)
  := do
  let (i, v, v1, meter1) ←
    signature.origins.Component.link_loop self arena dir system meter 0#usize
  ok ({ addresses := i, nodes := v, lifts := v1 }, meter1)

@[rust_loop]
def signature.origins.Component.expand_loop
  (self : signature.origins.Component) (i : Std.Usize)
  (earlier : Slice signature.origins.Cycle) (roots : signature.origins.Roots)
  (queue : alloc.vec.Vec Std.Usize) (meter : budget.Meter) (j : Std.Usize) :
  Result (signature.origins.Roots × (alloc.vec.Vec Std.Usize) × budget.Meter)
  := do
  let v ← signature.origins.Component.at self i
  let s := alloc.vec.Vec.deref v.edges
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
      signature.origins.Edge) s j
  match o with
  | none => ok (roots, queue, meter)
  | some edge =>
    let (roots1, queue1, meter1) ←
      match edge with
      | signature.origins.Edge.Leaf root =>
        do
        let (roots2, meter2) ←
          signature.origins.Roots.expand roots root earlier meter
        ok (roots2, queue, meter2)
      | signature.origins.Edge.Via next =>
        do
        let queue2 ← alloc.vec.Vec.push queue next
        ok (roots, queue2, meter)
    let j1 ← lift (core.num.Usize.saturating_add j 1#usize)
    signature.origins.Component.expand_loop self i earlier roots1 queue1 meter1
      j1
partial_fixpoint

@[reducible]
def signature.origins.Component.expand
  (self : signature.origins.Component) (i : Std.Usize)
  (earlier : Slice signature.origins.Cycle) (roots : signature.origins.Roots)
  (queue : alloc.vec.Vec Std.Usize) (meter : budget.Meter) :
  Result (signature.origins.Roots × (alloc.vec.Vec Std.Usize) × budget.Meter)
  := do
  signature.origins.Component.expand_loop self i earlier roots queue meter
    0#usize

@[rust_loop]
def signature.origins.Component.roots_loop1
  (self : signature.origins.Component)
  (earlier : Slice signature.origins.Cycle) (meter : budget.Meter)
  (roots : signature.origins.Roots) (queue : alloc.vec.Vec Std.Usize)
  (seen : scope.Index Unit) (next : Std.Usize) :
  Result (budget.Meter × signature.origins.Roots)
  := do
  let s := alloc.vec.Vec.deref queue
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize) s
      next
  match o with
  | none => ok (meter, roots)
  | some i =>
    let (b, meter1) ← budget.Meter.spend meter 1#usize
    let (meter2, roots1, queue1, seen1) ←
      if b
      then
        do
        let (b1, seen2) ← scope.Index.insert seen i 0#usize ()
        let (m, r, v) ←
          if b1
          then
            do
            let (roots2, queue2, meter3) ←
              signature.origins.Component.expand self i earlier roots queue
                meter1
            ok (meter3, roots2, queue2)
          else ok (meter1, roots, queue)
        ok (m, r, v, seen2)
      else ok (meter1, roots, queue, seen)
    let next1 ← lift (core.num.Usize.saturating_add next 1#usize)
    signature.origins.Component.roots_loop1 self earlier meter2 roots1 queue1
      seen1 next1
partial_fixpoint

def signature.origins.Component.roots
  (self : signature.origins.Component) (path : Slice Std.Usize)
  (offset : Std.Usize) (earlier : Slice signature.origins.Cycle)
  (meter : budget.Meter) :
  Result ((alloc.vec.Vec signature.origins.Root) × budget.Meter)
  := do
  let c ← catalog.Catalog.new
  let i ← core.slice.Slice.iter path
  let iter ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Std.Usize) i
  let queue ←
    signature.origins.Component.roots_loop0 iter offset (alloc.vec.Vec.new
      Std.Usize)
  let seen ← scope.Index.new Unit
  let (meter1, roots) ←
    signature.origins.Component.roots_loop1 self earlier meter
      { seen := c, items := (alloc.vec.Vec.new signature.origins.Root) } queue
      seen 0#usize
  ok (roots.items, meter1)

def signature.origins.Component.cycle
  (self : signature.origins.Component) (current : Std.Usize)
  (path : Slice Std.Usize) (offset : Std.Usize)
  (cycles : alloc.vec.Vec signature.origins.Cycle) (meter : budget.Meter) :
  Result (graph.Pattern × (alloc.vec.Vec signature.origins.Cycle) ×
    budget.Meter)
  := do
  let s := alloc.vec.Vec.deref cycles
  let (roots, meter1) ←
    signature.origins.Component.roots self path offset s meter
  let i := alloc.vec.Vec.len roots
  if i = 1#usize
  then
    let s1 := alloc.vec.Vec.deref roots
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
        signature.origins.Root) s1 0#usize
    match o with
    | none =>
      let i1 ← core.slice.Slice.iter path
      let iter ←
        core.iter.traits.iterator.Iterator.enumerate.trait_default
          (core.iter.traits.iterator.IteratorSliceIter Std.Usize) i1
      let equations ←
        signature.origins.Component.cycle_loop0 iter self offset
          (alloc.vec.Vec.new signature.Key)
      let v ← signature.origins.Component.at self current
      let index := alloc.vec.Vec.len cycles
      let cycles1 ←
        alloc.vec.Vec.push cycles ({ «name» := v.name, equations, roots } :
          signature.origins.Cycle)
      ok
        ({
           kind :=
             (graph.PatternKind.Bind
               {
                 record := (graph.Record.Cycle index),
                 original := none,
                 «name» := v.name,
                 mode := graph.Mode.Normal,
                 marker := none,
                 hole := false,
                 entry := 0#usize
               }),
           written := none,
           origin := none
         }, cycles1, meter1)
    | some «only» => ok («only».parameter, cycles, meter1)
  else
    let i1 ← core.slice.Slice.iter path
    let iter ←
      core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter Std.Usize) i1
    let equations ←
      signature.origins.Component.cycle_loop1 iter self offset
        (alloc.vec.Vec.new signature.Key)
    let v ← signature.origins.Component.at self current
    let index := alloc.vec.Vec.len cycles
    let cycles1 ←
      alloc.vec.Vec.push cycles ({ «name» := v.name, equations, roots } :
        signature.origins.Cycle)
    ok
      ({
         kind :=
           (graph.PatternKind.Bind
             {
               record := (graph.Record.Cycle index),
               original := none,
               «name» := v.name,
               mode := graph.Mode.Normal,
               marker := none,
               hole := false,
               entry := 0#usize
             }),
         written := none,
         origin := none
       }, cycles1, meter1)

@[rust_loop]
def signature.origins.Component.trace_loop
  (self : signature.origins.Component) (path : alloc.vec.Vec Std.Usize)
  (cycles : alloc.vec.Vec signature.origins.Cycle) (meter : budget.Meter)
  (visited : scope.Index Std.Usize) (i : Std.Usize) :
  Result ((Option graph.Pattern) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    signature.origins.Cycle) × budget.Meter)
  := do
  let v ← signature.origins.Component.at self i
  match v.resolved with
  | none =>
    let o ← scope.Index.get visited i 0#usize
    match o with
    | none =>
      let i1 := alloc.vec.Vec.len path
      let (_, visited1) ← scope.Index.insert visited i 0#usize i1
      let path1 ← alloc.vec.Vec.push path i
      let s := alloc.vec.Vec.deref v.edges
      let o1 ←
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
          signature.origins.Edge) s 0#usize
      match o1 with
      | none =>
        let i2 := v.equation
        let meter1 ← budget.Meter.stop meter (budget.Stop.Alternatives i2)
        ok (none, path1, cycles, meter1)
      | some e =>
        match e with
        | signature.origins.Edge.Leaf r =>
          ok (some r.parameter, path1, cycles, meter)
        | signature.origins.Edge.Via next =>
          signature.origins.Component.trace_loop self path1 cycles meter
            visited1 next
    | some offset =>
      let s := alloc.vec.Vec.deref path
      let (p, cycles1, meter1) ←
        signature.origins.Component.cycle self i s offset cycles meter
      ok (some p, path, cycles1, meter1)
  | some _ => ok (v.resolved, path, cycles, meter)
partial_fixpoint

def signature.origins.Component.trace
  (self : signature.origins.Component) (start : Std.Usize)
  (path : alloc.vec.Vec Std.Usize)
  (cycles : alloc.vec.Vec signature.origins.Cycle) (meter : budget.Meter) :
  Result ((Option graph.Pattern) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    signature.origins.Cycle) × budget.Meter)
  := do
  let visited ← scope.Index.new Std.Usize
  signature.origins.Component.trace_loop self path cycles meter visited start

@[rust_loop]
def signature.origins.Component.derive_loop
  (self : signature.origins.Component)
  (cycles : alloc.vec.Vec signature.origins.Cycle) (meter : budget.Meter)
  (i : Std.Usize) :
  Result ((scope.Index Std.Usize) × (alloc.vec.Vec signature.origins.Vertex)
    × (alloc.vec.Vec (alloc.vec.Vec signature.lists.Lift)) × (alloc.vec.Vec
    signature.origins.Cycle) × budget.Meter)
  := do
  let i1 := alloc.vec.Vec.len self.nodes
  if i < i1
  then
    let b := core.option.Option.is_none meter.failure
    if b
    then
      let v ← signature.origins.Component.at self i
      let b1 := core.option.Option.is_none v.resolved
      let (self1, cycles1, meter1) ←
        if b1
        then
          do
          let (o, path, cycles2, meter2) ←
            signature.origins.Component.trace self i (alloc.vec.Vec.new
              Std.Usize) cycles meter
          let c ←
            match o with
            | none => ok self
            | some origin =>
              let s := alloc.vec.Vec.deref path
              signature.origins.Component.fill self s origin
          ok (c, cycles2, meter2)
        else ok (self, cycles, meter)
      let i2 ← lift (core.num.Usize.saturating_add i 1#usize)
      signature.origins.Component.derive_loop self1 cycles1 meter1 i2
    else ok (self.addresses, self.nodes, self.lifts, cycles, meter)
  else ok (self.addresses, self.nodes, self.lifts, cycles, meter)
partial_fixpoint

def signature.origins.Component.derive
  (self : signature.origins.Component)
  (cycles : alloc.vec.Vec signature.origins.Cycle) (meter : budget.Meter) :
  Result (signature.origins.Component × (alloc.vec.Vec
    signature.origins.Cycle) × budget.Meter)
  := do
  let (i, v, v1, cycles1, meter1) ←
    signature.origins.Component.derive_loop self cycles meter 0#usize
  ok ({ addresses := i, nodes := v, lifts := v1 }, cycles1, meter1)

@[rust_loop]
def signature.origins.Component.changes_loop1
  (iter : core.slice.iter.Iter signature.origins.Vertex) (arena : graph.Graph)
  (token : graph.Patterns) (known : catalog.Table graph.Pattern)
  (out : alloc.vec.Vec (scope.Index graph.Pattern)) :
  Result (alloc.vec.Vec (scope.Index graph.Pattern))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok out
  | some node =>
    match node.resolved with
    | none =>
      signature.origins.Component.changes_loop1 iter1 arena token known out
    | some origin =>
      let p ← signature.origins.Address.read node.at arena
      let (o1, known1) ← signature.origins.leaf p origin node.at token known
      match o1 with
      | none =>
        signature.origins.Component.changes_loop1 iter1 arena token known1 out
      | some p1 =>
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
        let (o2, get_mut_back) ←
          core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
            (scope.Index graph.Pattern)) s node.member
        match o2 with
        | none =>
          let s1 := get_mut_back none
          let out1 := deref_mut_back s1
          signature.origins.Component.changes_loop1 iter1 arena token known1
            out1
        | some change =>
          let i := node.name
          let (_, change1) ← scope.Index.insert change i 0#usize p1
          let s1 := get_mut_back (some change1)
          let out1 := deref_mut_back s1
          signature.origins.Component.changes_loop1 iter1 arena token known1
            out1
partial_fixpoint

def signature.origins.Component.changes
  (self : signature.origins.Component) (arena : graph.Graph)
  (keys : Slice signature.Key) :
  Result ((alloc.vec.Vec (scope.Index graph.Pattern)) × graph.Graph)
  := do
  let (token, arena1) ←
    graph.Graph.signature arena (alloc.vec.Vec.new graph.Pattern)
  let known ← catalog.Table.new graph.Pattern
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      keys
  let out ←
    signature.origins.Component.changes_loop0 iter (alloc.vec.Vec.new
      (scope.Index graph.Pattern))
  let s := alloc.vec.Vec.deref self.nodes
  let iter1 ← core.slice.Slice.iter s
  let out1 ←
    signature.origins.Component.changes_loop1 iter1 arena1 token known out
  ok (out1, arena1)

@[rust_loop]
def signature.replay.Replay.step_loop
  (iter : core.slice.iter.Iter signature.Key) (self : signature.replay.Replay)
  (arena : graph.Graph) (scopes : scope.Scopes) (map : overlay.Map)
  (system : signature.System) (meter : budget.Meter)
  (next : alloc.vec.Vec signature.Answer) :
  Result ((alloc.vec.Vec signature.Answer) × signature.replay.Replay ×
    graph.Graph × budget.Meter)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (next, self, arena, meter)
  | some k =>
    let eq ← signature.System.equation system k
    let i := alloc.vec.Vec.len eq.reads
    let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
    let (b, meter1) ← budget.Meter.spend meter i1
    if b
    then
      let count := alloc.vec.Vec.len arena.patterns
      let (lifts, self1, arena1, meter2) ←
        signature.replay.Replay.lifts self arena map system k meter1
      let s := alloc.vec.Vec.deref lifts
      let (a, l, arena2, meter3) ←
        signature.lists.Lists.complete self1.lists arena1 scopes eq s meter2
      let next1 ← alloc.vec.Vec.push next a
      let i2 := alloc.vec.Vec.len arena2.patterns
      let i3 ← lift (core.num.Usize.saturating_sub i2 count)
      let (_, meter4) ← budget.Meter.allocate meter3 i3
      signature.replay.Replay.step_loop iter1 { self1 with lists := l } arena2
        scopes map system meter4 next1
    else
      signature.replay.Replay.step_loop iter1 self arena scopes map system
        meter1 next
partial_fixpoint

def signature.replay.Replay.step
  (self : signature.replay.Replay) (arena : graph.Graph)
  (scopes : scope.Scopes) (map : overlay.Map) (system : signature.System)
  (keys : Slice signature.Key) (meter : budget.Meter) :
  Result ((alloc.vec.Vec signature.Answer) × signature.replay.Replay ×
    graph.Graph × budget.Meter)
  := do
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      keys
  signature.replay.Replay.step_loop iter self arena scopes map system meter
    (alloc.vec.Vec.new signature.Answer)

@[rust_loop]
def signature.replay.Replay.settle_loop
  (self : signature.replay.Replay) (arena : graph.Graph)
  (scopes : scope.Scopes) (map : overlay.Map) (system : signature.System)
  (keys : Slice signature.Key) (meter : budget.Meter) (settled : Bool) :
  Result (signature.replay.Replay × graph.Graph × budget.Meter)
  := do
  if settled
  then ok (self, arena, meter)
  else
    let b := core.option.Option.is_none meter.failure
    if b
    then
      let (next, self1, arena1, meter1) ←
        signature.replay.Replay.step self arena scopes map system keys meter
      let b1 := core.option.Option.is_none meter1.failure
      if b1
      then
        let s := alloc.vec.Vec.deref next
        let (settled1, self2) ←
          signature.replay.Replay.store self1 arena1 keys s
        signature.replay.Replay.settle_loop self2 arena1 scopes map system keys
          meter1 settled1
      else
        signature.replay.Replay.settle_loop self1 arena1 scopes map system keys
          meter1 settled
    else ok (self, arena, meter)
partial_fixpoint

@[reducible]
def signature.replay.Replay.settle
  (self : signature.replay.Replay) (arena : graph.Graph)
  (scopes : scope.Scopes) (map : overlay.Map) (system : signature.System)
  (keys : Slice signature.Key) (meter : budget.Meter) :
  Result (signature.replay.Replay × graph.Graph × budget.Meter)
  := do
  signature.replay.Replay.settle_loop self arena scopes map system keys meter
    false

@[rust_loop]
def signature.replay.Replay.seal_loop0
  (iter : core.slice.iter.Iter signature.Key) (self : signature.replay.Replay)
  (arena : graph.Graph) (map : overlay.Map) (system : signature.System)
  (meter : budget.Meter) (work : signature.origins.Component) :
  Result (signature.replay.Replay × graph.Graph × budget.Meter ×
    signature.origins.Component)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (self, arena, meter, work)
  | some k =>
    let (lifts, self1, arena1, meter1) ←
      signature.replay.Replay.lifts self arena map system k meter
    let answer ← signature.replay.Replay.cell self1 k
    let e ← signature.System.equation system k
    let (work1, d, meter2) ←
      signature.origins.Component.add work arena1 self1.first (k, e.own,
        answer) lifts meter1
    signature.replay.Replay.seal_loop0 iter1 { self1 with first := d } arena1
      map system meter2 work1
partial_fixpoint

@[rust_loop]
def signature.replay.Replay.seal_loop1
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter
  signature.Key)) (self : signature.replay.Replay) (arena : graph.Graph)
  (meter : budget.Meter) (changes : alloc.vec.Vec (scope.Index graph.Pattern))
  :
  Result (signature.replay.Replay × graph.Graph × budget.Meter)
  := do
  let (o, iter1) ←
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter signature.Key) iter
  match o with
  | none => ok (self, arena, meter)
  | some p =>
    let (i, k) := p
    let s := alloc.vec.Vec.deref changes
    let o1 ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (scope.Index
        graph.Pattern)) s i
    match o1 with
    | none => signature.replay.Replay.seal_loop1 iter1 self arena meter changes
    | some change =>
      let i1 ← scope.Index.len change
      if i1 != 0#usize
      then
        let answer ← signature.replay.Replay.cell self k
        let (list, arena1, meter1) ←
          signature.origins.nested.replaced arena answer.patterns change meter
        let (p1, l) ← signature.lists.Lists.flat self.lists arena1 list
        let self1 ←
          signature.replay.Replay.set { self with lists := l } k
            { answer with patterns := p1 }
        signature.replay.Replay.seal_loop1 iter1 self1 arena1 meter1 changes
      else signature.replay.Replay.seal_loop1 iter1 self arena meter changes
partial_fixpoint

def signature.replay.Replay.seal
  (self : signature.replay.Replay) (arena : graph.Graph) (map : overlay.Map)
  (system : signature.System) (keys : Slice signature.Key)
  (meter : budget.Meter) :
  Result (signature.replay.Replay × graph.Graph × budget.Meter)
  := do
  let work ← signature.origins.Component.new
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      keys
  let (self1, arena1, meter1, work1) ←
    signature.replay.Replay.seal_loop0 iter self arena map system meter work
  let b ← signature.origins.Component.is_empty work1
  if b
  then ok (self1, arena1, meter1)
  else
    let b1 := core.option.Option.is_some meter1.failure
    if b1
    then ok (self1, arena1, meter1)
    else
      let (work2, meter2) ←
        signature.origins.Component.link work1 arena1 self1.first system meter1
      let (work3, v, meter3) ←
        signature.origins.Component.derive work2 self1.cycles meter2
      let b2 := core.option.Option.is_none meter3.failure
      if b2
      then
        let (changes, arena2) ←
          signature.origins.Component.changes work3 arena1 keys
        let i ← core.slice.Slice.iter keys
        let iter1 ←
          core.iter.traits.iterator.Iterator.enumerate.trait_default
            (core.iter.traits.iterator.IteratorSliceIter signature.Key) i
        signature.replay.Replay.seal_loop1 iter1 { self1 with cycles := v }
          arena2 meter3 changes
      else ok ({ self1 with cycles := v }, arena1, meter3)

def signature.replay.Replay.group
  (self : signature.replay.Replay) (arena : graph.Graph)
  (scopes : scope.Scopes) (map : overlay.Map) (system : signature.System)
  (keys : Slice signature.Key) (meter : budget.Meter) :
  Result (signature.replay.Replay × graph.Graph × budget.Meter)
  := do
  let closed ← signature.shapes.answer arena 0#usize
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      keys
  let self1 ← signature.replay.Replay.group_loop iter self closed
  let (gate, self2, arena1, meter1) ←
    signature.replay.Replay.step self1 arena scopes map system keys meter
  let s := alloc.vec.Vec.deref gate
  let (_, self3) ← signature.replay.Replay.store self2 arena1 keys s
  let s1 := alloc.vec.Vec.deref self3.classes
  let b ← signature.rounds.has_internal system keys s1
  if b
  then
    let b1 ← signature.replay.Replay.lifting self3 keys
    if b1
    then
      let (self4, arena2, meter2) ←
        signature.replay.Replay.settle self3 arena1 scopes map system keys
          meter1
      let b2 := core.option.Option.is_none meter2.failure
      if b2
      then signature.replay.Replay.seal self4 arena2 map system keys meter2
      else ok (self4, arena2, meter2)
    else ok (self3, arena1, meter1)
  else ok (self3, arena1, meter1)

@[rust_loop]
def signature.replay.Replay.unit_loop
  (iter : core.slice.iter.Iter (alloc.vec.Vec signature.Key))
  (self : signature.replay.Replay) (arena : graph.Graph)
  (scopes : scope.Scopes) (map : overlay.Map) (system : signature.System)
  (meter : budget.Meter) :
  Result (signature.replay.Replay × graph.Graph × budget.Meter)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (self, arena, meter)
  | some members =>
    let i := alloc.vec.Vec.len members
    let (b, meter1) ← budget.Meter.spend meter i
    if b
    then
      let s := alloc.vec.Vec.deref members
      let (self1, arena1, meter2) ←
        signature.replay.Replay.group self arena scopes map system s meter1
      signature.replay.Replay.unit_loop iter1 self1 arena1 scopes map system
        meter2
    else
      signature.replay.Replay.unit_loop iter1 self arena scopes map system
        meter1
partial_fixpoint

def signature.replay.Replay.unit
  (self : signature.replay.Replay) (arena : graph.Graph)
  (scopes : scope.Scopes) (map : overlay.Map) (system : signature.System)
  (keys : Slice signature.Key) (meter : budget.Meter) :
  Result (signature.replay.Replay × graph.Graph × budget.Meter)
  := do
  let domain ← signature.components.Domain.of system keys
  let s := alloc.vec.Vec.deref self.classes
  let partition ← signature.components.Domain.groups domain system s false
  let s1 := alloc.vec.Vec.deref partition.groups
  let iter ← core.slice.Slice.iter s1
  signature.replay.Replay.unit_loop iter self arena scopes map system meter

@[rust_loop]
def signature.replay.Replay.differing_loop
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter
  signature.Answer)) (arena : graph.Graph) (selection : signature.Selection) :
  Result (Option Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter signature.Answer) iter
  match o with
  | none => ok none
  | some p =>
    let (i, answer) := p
    let s := alloc.vec.Vec.deref selection.answers
    let o1 ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option
        signature.Answer)) s i
    match o1 with
    | none => signature.replay.Replay.differing_loop iter1 arena selection
    | some o2 =>
      match o2 with
      | none => signature.replay.Replay.differing_loop iter1 arena selection
      | some selected =>
        let b ← signature.shapes.same arena selected answer
        if b
        then signature.replay.Replay.differing_loop iter1 arena selection
        else ok (some i)
partial_fixpoint

def signature.replay.Replay.differing
  (self : signature.replay.Replay) (arena : graph.Graph)
  (selection : signature.Selection) :
  Result (Option Std.Usize)
  := do
  let s := alloc.vec.Vec.deref self.cells
  let i ← core.slice.Slice.iter s
  let iter ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter signature.Answer) i
  signature.replay.Replay.differing_loop iter arena selection

@[rust_loop]
def signature.replay.Replay.publish_loop
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter
  signature.Answer)) (selection : signature.Selection) :
  Result signature.Selection
  := do
  let (o, iter1) ←
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter signature.Answer) iter
  match o with
  | none => ok selection
  | some p =>
    let (i, answer) := p
    if answer.lifted
    then
      let (s, deref_mut_back) ←
        lift (alloc.vec.Vec.deref_mut selection.answers)
      let (o1, get_mut_back) ←
        core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice (Option
          signature.Answer)) s i
      match o1 with
      | none =>
        let s1 := get_mut_back none
        let v := deref_mut_back s1
        signature.replay.Replay.publish_loop iter1
          { selection with answers := v }
      | some slot =>
        let b := core.option.Option.is_some slot
        if b
        then
          let s1 := get_mut_back (some (some answer))
          let v := deref_mut_back s1
          signature.replay.Replay.publish_loop iter1
            { selection with answers := v }
        else
          let s1 := get_mut_back o1
          let v := deref_mut_back s1
          signature.replay.Replay.publish_loop iter1
            { selection with answers := v }
    else signature.replay.Replay.publish_loop iter1 selection
partial_fixpoint

def signature.replay.Replay.publish
  (self : signature.replay.Replay) (arena : graph.Graph)
  (selection : signature.Selection) (meter : budget.Meter) :
  Result (signature.Selection × budget.Meter)
  := do
  let o ← signature.replay.Replay.differing self arena selection
  match o with
  | none =>
    let s := alloc.vec.Vec.deref self.cells
    let i ← core.slice.Slice.iter s
    let iter ←
      core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter signature.Answer) i
    let selection1 ← signature.replay.Replay.publish_loop iter selection
    ok (selection1, meter)
  | some i =>
    let meter1 ← budget.Meter.stop meter (budget.Stop.Alternatives i)
    ok (selection, meter1)

@[rust_loop]
def signature.replay.resolve_loop1
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter
  (alloc.vec.Vec signature.Key))) (arena : graph.Graph) (scopes : scope.Scopes)
  (map : overlay.Map) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec signature.Key))
  (v1 : alloc.vec.Vec signature.Equation) (i : Std.Usize)
  (v2 : alloc.vec.Vec signature.Use) (v3 : alloc.vec.Vec signature.Signature)
  (v4 : alloc.vec.Vec (alloc.vec.Vec graph.Name))
  (v5 : alloc.vec.Vec graph.Instance)
  (v6 : alloc.vec.Vec (alloc.vec.Vec graph.Node))
  (v7 : alloc.vec.Vec signature.seal.Plan)
  (i1 : scope.Index signature.lists.Form) (t : catalog.Table Bool)
  (i2 : scope.Index Bool) (v8 : alloc.vec.Vec signature.origins.Cycle)
  (v9 : alloc.vec.Vec (Option signature.Answer))
  (v10 : alloc.vec.Vec signature.Refusal)
  (v11 : alloc.vec.Vec (Option (Std.Usize × Std.Usize × Std.Usize)))
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option Std.Usize)
  (meter : budget.Meter) (replay : signature.replay.Replay) :
  Result (graph.Graph × budget.Meter × signature.replay.Replay)
  := do
  let (o1, iter1) ←
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec
      signature.Key)) iter
  match o1 with
  | none => ok (arena, meter, replay)
  | some p =>
    let (unit, keys) := p
    let b1 ←
      signature.Selection.refused
        {
          finished := b,
          system :=
            {
              units := v,
              equations := v1,
              earlier := i,
              uses := v2,
              signatures := v3,
              conflicts := v4,
              order := v5,
              rows := v6
            },
          plans := v7,
          forms := i1,
          bundles := t,
          gates := i2,
          cycles := v8,
          answers := v9,
          refusals := v10,
          ranges := v11,
          rounds := i3,
          classifications := i4,
          interrupted := o
        } unit
    if b1
    then
      signature.replay.resolve_loop1 iter1 arena scopes map b v v1 i v2 v3 v4
        v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o meter replay
    else
      let s := alloc.vec.Vec.deref keys
      let (replay1, arena1, meter1) ←
        signature.replay.Replay.unit replay arena scopes map
          {
            units := v,
            equations := v1,
            earlier := i,
            uses := v2,
            signatures := v3,
            conflicts := v4,
            order := v5,
            rows := v6
          } s meter
      signature.replay.resolve_loop1 iter1 arena1 scopes map b v v1 i v2 v3 v4
        v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o meter1 replay1
partial_fixpoint

def signature.replay.resolve
  (arena : graph.Graph) (scopes : scope.Scopes) (map : overlay.Map)
  (selection : signature.Selection) (meter : budget.Meter) :
  Result (Bool × graph.Graph × signature.Selection × budget.Meter)
  := do
  let absent ← signature.shapes.answer arena 0#usize
  let s := alloc.vec.Vec.deref selection.answers
  let i ← core.slice.Slice.iter s
  let iter ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter (Option signature.Answer)) i
  let (s1, classes, cells, lifted) ←
    signature.replay.resolve_loop0 iter selection.system (alloc.vec.Vec.new
      Bool) (alloc.vec.Vec.new signature.Answer) false absent
  if lifted
  then
    let i1 ← scope.Index.new signature.lists.Form
    let (i2, i3) := core.mem.replace selection.forms i1
    let l ← signature.lists.Lists.new i2
    let d ← signature.origins.Directory.new
    let (v, v1) :=
      core.mem.replace selection.cycles (alloc.vec.Vec.new
        signature.origins.Cycle)
    let s2 := alloc.vec.Vec.deref s1.units
    let i4 ← core.slice.Slice.iter s2
    let iter1 ←
      core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter (alloc.vec.Vec
        signature.Key)) i4
    let (arena1, meter1, replay) ←
      signature.replay.resolve_loop1 iter1 arena scopes map selection.finished
        s1.units s1.equations s1.earlier s1.uses s1.signatures s1.conflicts
        s1.order s1.rows selection.plans i3 selection.bundles selection.gates
        v1 selection.answers selection.refusals selection.ranges
        selection.rounds selection.classifications selection.interrupted meter
        { classes, cells, lists := l, first := d, cycles := v }
    let b := core.option.Option.is_none meter1.failure
    if b
    then
      let (selection1, meter2) ←
        signature.replay.Replay.publish replay arena1
          { selection with system := s1, forms := i3, cycles := v1 } meter1
      ok (true, arena1,
        { selection1 with forms := replay.lists.forms, cycles := replay.cycles
        }, meter2)
    else
      ok (true, arena1,
        {
          selection
            with
            system := s1, forms := replay.lists.forms, cycles := replay.cycles
        }, meter1)
  else ok (false, arena, { selection with system := s1 }, meter)

def signature.prepare_rewrite
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (result : signature.Selection) (meter : budget.Meter) :
  Result (graph.Graph × signature.Selection × budget.Meter)
  := do
  let (lifted, arena1, result1, meter1) ←
    signature.replay.resolve arena scopes map result meter
  let (result2, meter2) ←
    signature.equations.Selection.close result1 arena1 scopes facts map meter1
  let (result3, meter3) ←
    signature.seal.Selection.seal result2 arena1 scopes meter2
  let (result4, meter4) ←
    signature.roles.markers.Selection.marked result3 arena1 scopes facts map
      meter3
  if lifted
  then
    let b := core.option.Option.is_none meter4.failure
    if b
    then
      let (result5, meter5) ←
        signature.bundles.Selection.arrange result4 arena1 scopes map meter4
      ok (arena1, result5, meter5)
    else ok (arena1, result4, meter4)
  else ok (arena1, result4, meter4)

structure structure.inputs.Vote where
  «name» : graph.Name
  first : Option structure.Input
  waiting : Bool
  left : Std.U64
  right : Std.U64
  place : Std.Usize

def structure.inputs.Vote.Insts.CoreCloneClone.clone
  (self : structure.inputs.Vote) : Result structure.inputs.Vote := do
  ok self

@[reducible]
def structure.inputs.Vote.Insts.CoreCloneClone : core.clone.Clone
  structure.inputs.Vote := {
  clone := structure.inputs.Vote.Insts.CoreCloneClone.clone
}

@[reducible]
def structure.inputs.Vote.Insts.CoreMarkerCopy : core.marker.Copy
  structure.inputs.Vote := {
  cloneInst := structure.inputs.Vote.Insts.CoreCloneClone
}

def structure.inputs.Vote.new
  («name» : graph.Name) : Result structure.inputs.Vote := do
  ok
    {
      «name»,
      first := none,
      waiting := false,
      left := 0#u64,
      right := 0#u64,
      place := 0#usize
    }

def structure.inputs.Vote.weight
  (self : structure.inputs.Vote) (left : Std.Usize) (right : Std.Usize) :
  Result structure.inputs.Vote
  := do
  let i ← lift (UScalar.cast .U64 left)
  let o ← lift (U64.checked_add self.left i)
  let i1 ← lift (UScalar.cast .U64 right)
  let o1 ← lift (U64.checked_add self.right i1)
  match o with
  | none => fail panic
  | some a =>
    match o1 with
    | none => fail panic
    | some b => ok { self with left := a, right := b }

def structure.inputs.Vote.remaining
  (self : structure.inputs.Vote) (direction : structure.inputs.Direction) :
  Result Std.U64
  := do
  match direction with
  | structure.inputs.Direction.Left =>
    ok (core.num.U64.saturating_sub self.left self.right)
  | structure.inputs.Direction.Right =>
    ok (core.num.U64.saturating_sub self.right self.left)

def structure.inputs.Vote.step
  (self : structure.inputs.Vote) (direction : structure.inputs.Direction) :
  Result structure.inputs.Vote
  := do
  match direction with
  | structure.inputs.Direction.Left =>
    let i ← lift (core.num.U64.saturating_sub self.left 1#u64)
    ok { self with left := i }
  | structure.inputs.Direction.Right =>
    let i ← lift (core.num.U64.saturating_sub self.right 1#u64)
    ok { self with right := i }

structure structure.inputs.Votes where
  index : scope.Index Std.Usize
  values : alloc.vec.Vec structure.inputs.Vote
  order : alloc.vec.Vec Std.Usize
  original : alloc.vec.Vec Std.Usize

def structure.inputs.Votes.new : Result structure.inputs.Votes := do
  let i ← scope.Index.new Std.Usize
  ok
    {
      index := i,
      values := (alloc.vec.Vec.new structure.inputs.Vote),
      order := (alloc.vec.Vec.new Std.Usize),
      original := (alloc.vec.Vec.new Std.Usize)
    }

def structure.inputs.Votes.id
  (self : structure.inputs.Votes) («name» : graph.Name) :
  Result (Std.Usize × structure.inputs.Votes)
  := do
  let o ← scope.Index.get self.index «name» 0#usize
  match o with
  | none =>
    let v := alloc.vec.Vec.len self.values
    let (_, i) ← scope.Index.insert self.index «name» 0#usize v
    let v1 ← structure.inputs.Vote.new «name»
    let v2 ← alloc.vec.Vec.push self.values v1
    ok (v, { self with index := i, values := v2 })
  | some v => ok (v, self)

def structure.inputs.Votes.edit
  (self : structure.inputs.Votes) (key : Std.Usize) :
  Result (structure.inputs.Vote × (structure.inputs.Vote →
    structure.inputs.Votes))
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.values)
  let (o, get_mut_back) ←
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      structure.inputs.Vote) s key
  match o with
  | none => fail panic
  | some v =>
    let back :=
      fun v1 =>
        let s1 := get_mut_back (some v1)
        let v2 := deref_mut_back s1
        { self with values := v2 }
    ok (v, back)

def structure.inputs.Votes.vote
  (self : structure.inputs.Votes) (key : Std.Usize) :
  Result structure.inputs.Vote
  := do
  let s := alloc.vec.Vec.deref self.values
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
      structure.inputs.Vote) s key
  match o with
  | none => fail panic
  | some v => ok v

@[rust_loop]
def structure.inputs.Votes.record_loop
  (current : graph.Node) (self : structure.inputs.Votes) (arena : graph.Graph)
  (scopes : scope.Scopes) (key : Std.Usize) :
  Result structure.inputs.Votes
  := do
  let o ← scope.Scopes.site scopes current
  match o with
  | none => ok self
  | some edge =>
    match edge.parent with
    | none => ok self
    | some parent =>
      let e ← graph.Graph.expr arena parent
      match e.term with
      | graph.Term.Number _ => ok self
      | graph.Term.Text _ _ => ok self
      | graph.Term.Boolean _ => ok self
      | graph.Term.Empty => ok self
      | graph.Term.Read _ => ok self
      | graph.Term.Parameter _ => ok self
      | graph.Term.Hole => ok self
      | graph.Term.Grace _ left right =>
        let (v, edit_back) ← structure.inputs.Votes.edit self key
        let v1 ← structure.inputs.Vote.weight v left right
        let self1 := edit_back v1
        structure.inputs.Votes.record_loop parent self1 arena scopes key
      | graph.Term.Block _ => ok self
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

def structure.inputs.Votes.record
  (self : structure.inputs.Votes) (arena : graph.Graph) (scopes : scope.Scopes)
  (input : structure.Input) (enabled : Option Bool) :
  Result structure.inputs.Votes
  := do
  let (key, self1) ← structure.inputs.Votes.id self input.name
  let (self2, b) ←
    match enabled with
    | none => ok (self1, false)
    | some b1 => do
                 let b2 ← if b1
                            then ok false
                            else ok true
                 ok (self1, b2)
  if b
  then ok self2
  else
    let b1 := core.option.Option.is_none enabled
    if b1
    then
      let (v, edit_back) ← structure.inputs.Votes.edit self2 key
      ok (edit_back { v with waiting := true })
    else
      let v ← structure.inputs.Votes.vote self2 key
      let b2 := core.option.Option.is_none v.first
      let self3 ←
        if b2
        then
          do
          let i := alloc.vec.Vec.len self2.order
          let v1 ← alloc.vec.Vec.push self2.order key
          let v2 ← alloc.vec.Vec.push self2.original key
          let (vote, edit_back) ←
            structure.inputs.Votes.edit
              { self2 with order := v1, original := v2 } key
          ok (edit_back { vote with first := (some input), place := i })
        else ok self2
      structure.inputs.Votes.record_loop input.first self3 arena scopes key

def structure.inputs.Votes.move_to
  (self : structure.inputs.Votes) (key : Std.Usize) (i : Std.Usize) :
  Result structure.inputs.Votes
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.order)
  let (o, get_mut_back) ←
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      s i
  match o with
  | none => fail panic
  | some _ =>
    let s1 := get_mut_back (some key)
    let v := deref_mut_back s1
    let (v1, edit_back) ←
      structure.inputs.Votes.edit { self with order := v } key
    ok (edit_back { v1 with place := i })

@[rust_loop]
def structure.inputs.Votes.turn_loop
  (self : structure.inputs.Votes) (key : Std.Usize)
  (direction : structure.inputs.Direction) :
  Result structure.inputs.Votes
  := do
  let current ← structure.inputs.Votes.vote self key
  let amount ← structure.inputs.Vote.remaining current direction
  if amount = 0#u64
  then ok self
  else
    match direction with
    | structure.inputs.Direction.Left =>
      if current.place = 0#usize
      then ok self
      else
        let «to» ←
          lift (core.num.Usize.saturating_sub current.place 1#usize)
        let s := alloc.vec.Vec.deref self.order
        let o ←
          core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) s «to»
        match o with
        | none => ok self
        | some other =>
          let v ← structure.inputs.Votes.vote self other
          let i ←
            structure.inputs.Vote.remaining v structure.inputs.Direction.Left
          if i >= amount
          then ok self
          else
            let self1 ←
              structure.inputs.Votes.move_to self other current.place
            let self2 ← structure.inputs.Votes.move_to self1 key «to»
            let (v1, edit_back) ← structure.inputs.Votes.edit self2 key
            let v2 ←
              structure.inputs.Vote.step v1 structure.inputs.Direction.Left
            let self3 := edit_back v2
            structure.inputs.Votes.turn_loop self3 key
              structure.inputs.Direction.Left
    | structure.inputs.Direction.Right =>
      let «to» ← lift (core.num.Usize.saturating_add current.place 1#usize)
      let s := alloc.vec.Vec.deref self.order
      let o ←
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          s «to»
      match o with
      | none => ok self
      | some other =>
        let v ← structure.inputs.Votes.vote self other
        let i ←
          structure.inputs.Vote.remaining v structure.inputs.Direction.Right
        if i >= amount
        then ok self
        else
          let self1 ← structure.inputs.Votes.move_to self other current.place
          let self2 ← structure.inputs.Votes.move_to self1 key «to»
          let (v1, edit_back) ← structure.inputs.Votes.edit self2 key
          let v2 ←
            structure.inputs.Vote.step v1 structure.inputs.Direction.Right
          let self3 := edit_back v2
          structure.inputs.Votes.turn_loop self3 key
            structure.inputs.Direction.Right
partial_fixpoint

@[reducible]
def structure.inputs.Votes.turn
  (self : structure.inputs.Votes) (key : Std.Usize)
  (direction : structure.inputs.Direction) :
  Result structure.inputs.Votes
  := do
  structure.inputs.Votes.turn_loop self key direction

@[rust_loop]
def structure.inputs.Votes.chosen_loop
  (iter : core.slice.iter.Iter Std.Usize) (i : scope.Index Std.Usize)
  (v : alloc.vec.Vec structure.inputs.Vote) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (inputs : alloc.vec.Vec structure.Input) :
  Result (alloc.vec.Vec structure.Input)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok inputs
  | some key =>
    let v3 ←
      structure.inputs.Votes.vote
        { index := i, values := v, order := v1, original := v2 } key
    match v3.first with
    | none => structure.inputs.Votes.chosen_loop iter1 i v v1 v2 inputs
    | some input =>
      let inputs1 ← alloc.vec.Vec.push inputs input
      structure.inputs.Votes.chosen_loop iter1 i v v1 v2 inputs1
partial_fixpoint

def structure.inputs.Votes.chosen
  (self : structure.inputs.Votes) :
  Result (alloc.vec.Vec structure.Input)
  := do
  let s := alloc.vec.Vec.deref self.order
  let iter ← core.slice.Slice.iter s
  structure.inputs.Votes.chosen_loop iter self.index self.values self.order
    self.original (alloc.vec.Vec.new structure.Input)

@[rust_loop]
def structure.inputs.Votes.agrees_loop
  (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter
  Std.Usize)) (i : scope.Index Std.Usize)
  (v : alloc.vec.Vec structure.inputs.Vote) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (other : structure.inputs.Votes) (same : Bool)
  :
  Result Bool
  := do
  let (o, iter1) ←
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Std.Usize) iter
  match o with
  | none => ok same
  | some p =>
    let (i1, key) := p
    let s := alloc.vec.Vec.deref other.order
    let o1 ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize) s
        i1
    match o1 with
    | none => structure.inputs.Votes.agrees_loop iter1 i v v1 v2 other same
    | some found =>
      let v3 ←
        structure.inputs.Votes.vote
          { index := i, values := v, order := v1, original := v2 } key
      let i2 := v3.name
      let v4 ← structure.inputs.Votes.vote other found
      let i3 := v4.name
      if i2 != i3
      then structure.inputs.Votes.agrees_loop iter1 i v v1 v2 other false
      else structure.inputs.Votes.agrees_loop iter1 i v v1 v2 other same
partial_fixpoint

def structure.inputs.Votes.agrees
  (self : structure.inputs.Votes) (other : structure.inputs.Votes) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.order
  let i ← core.slice.Slice.iter s
  let iter ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Std.Usize) i
  structure.inputs.Votes.agrees_loop iter self.index self.values self.order
    self.original other true

@[rust_loop]
def structure.inputs.Votes.unknown_loop
  (iter : core.slice.iter.Iter structure.inputs.Vote)
  (undecided : alloc.vec.Vec graph.Name) :
  Result (alloc.vec.Vec graph.Name)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok undecided
  | some v =>
    if v.waiting
    then
      let b := core.option.Option.is_none v.first
      if b
      then
        let undecided1 ← alloc.vec.Vec.push undecided v.name
        structure.inputs.Votes.unknown_loop iter1 undecided1
      else structure.inputs.Votes.unknown_loop iter1 undecided
    else structure.inputs.Votes.unknown_loop iter1 undecided
partial_fixpoint

def structure.inputs.Votes.unknown
  (self : structure.inputs.Votes) : Result (alloc.vec.Vec graph.Name) := do
  let s := alloc.vec.Vec.deref self.values
  let iter ← core.slice.Slice.iter s
  structure.inputs.Votes.unknown_loop iter (alloc.vec.Vec.new graph.Name)

@[rust_loop]
def structure.inputs.Votes.reorder_loop0
  (self : structure.inputs.Votes) (i : Std.Usize) :
  Result (structure.inputs.Votes × Std.Usize)
  := do
  if i > 0#usize
  then
    let i1 ← lift (core.num.Usize.saturating_sub i 1#usize)
    let s := alloc.vec.Vec.deref self.original
    let o ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize) s
        i1
    match o with
    | none => structure.inputs.Votes.reorder_loop0 self i1
    | some key =>
      let self1 ←
        structure.inputs.Votes.turn self key structure.inputs.Direction.Right
      structure.inputs.Votes.reorder_loop0 self1 i1
  else ok (self, i)
partial_fixpoint

@[rust_loop]
def structure.inputs.Votes.reorder_loop1
  (self : structure.inputs.Votes) (i : Std.Usize) :
  Result ((scope.Index Std.Usize) × (alloc.vec.Vec structure.inputs.Vote) ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  let s := alloc.vec.Vec.deref self.original
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.Usize) s i
  match o with
  | none => ok (self.index, self.values, self.order, self.original)
  | some key =>
    let self1 ←
      structure.inputs.Votes.turn self key structure.inputs.Direction.Left
    let i1 ← lift (core.num.Usize.saturating_add i 1#usize)
    structure.inputs.Votes.reorder_loop1 self1 i1
partial_fixpoint

def structure.inputs.Votes.reorder
  (self : structure.inputs.Votes) : Result structure.inputs.Votes := do
  let i := alloc.vec.Vec.len self.original
  let (self1, i1) ← structure.inputs.Votes.reorder_loop0 self i
  let (i2, v, v1, v2) ← structure.inputs.Votes.reorder_loop1 self1 i1
  ok { index := i2, values := v, order := v1, original := v2 }

@[rust_loop]
def structure.inputs.Facts.votes_loop
  (iter : core.slice.iter.Iter graph.Node) (self : structure.Facts)
  (arena : graph.Graph) (scopes : scope.Scopes) (id : graph.Instance)
  (votes : structure.inputs.Votes) (runtime : Option Bool) :
  Result structure.inputs.Votes
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok votes
  | some n =>
    let e ← graph.Graph.expr arena n
    match e.term with
    | graph.Term.Number _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Text _ _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Boolean _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Empty =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Read «name» =>
      let o1 ← scope.Scopes.site scopes n
      match o1 with
      | none =>
        structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
          runtime
      | some site =>
        if site.in_open
        then
          structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
            runtime
        else
          let guard ← structure.fallback arena scopes n
          let ok1 ← structure.inputs.participates self arena id n guard
          let (iter2, b) ←
            match runtime with
            | none => ok (iter1, false)
            | some b1 => ok (iter1, b1)
          let ok2 ← if b
                      then ok (some false)
                      else ok ok1
          let b1 := core.option.Option.is_none runtime
          let ok3 ←
            if b1
            then
              do
              let b2 ←
                match ok2 with
                | none => ok false
                | some b3 => if b3
                             then ok false
                             else ok true
              if b2
              then ok ok2
              else ok none
            else ok ok2
          let votes1 ←
            structure.inputs.Votes.record votes arena scopes
              { «name», first := n, fallback := guard } ok3
          structure.inputs.Facts.votes_loop iter2 self arena scopes id votes1
            runtime
    | graph.Term.Parameter _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Hole =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Grace _ _ _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Block _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Capture _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.List _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Call _ _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Dot _ _ _ _ _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Select _ _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Spread _ _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Unary _ _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Binary _ _ _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
    | graph.Term.Comparison _ _ =>
      structure.inputs.Facts.votes_loop iter1 self arena scopes id votes
        runtime
partial_fixpoint

def structure.inputs.Facts.votes
  (self : structure.Facts) (arena : graph.Graph) (scopes : scope.Scopes)
  (id : graph.Instance) :
  Result structure.inputs.Votes
  := do
  let votes ← structure.inputs.Votes.new
  let runtime ← structure.queries.Facts.member_reference self arena id
  let l ← scope.Scopes.level scopes id
  let s := alloc.vec.Vec.deref l.occurrences
  let iter ← core.slice.Slice.iter s
  structure.inputs.Facts.votes_loop iter self arena scopes id votes runtime

@[rust_loop]
def structure.inputs.Facts.tally_loop
  (iter : core.slice.iter.Iter graph.Node) (self : structure.Facts)
  (arena : graph.Graph) (scopes : scope.Scopes) (id : graph.Instance)
  (votes : structure.inputs.Votes) :
  Result structure.inputs.Votes
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok votes
  | some n =>
    let o1 ← structure.inputs.Facts.counted self arena scopes id n
    match o1 with
    | none =>
      structure.inputs.Facts.tally_loop iter1 self arena scopes id votes
    | some input =>
      let votes1 ←
        structure.inputs.Votes.record votes arena scopes input (some true)
      structure.inputs.Facts.tally_loop iter1 self arena scopes id votes1
partial_fixpoint

def structure.inputs.Facts.tally
  (self : structure.Facts) (arena : graph.Graph) (scopes : scope.Scopes)
  (id : graph.Instance) (nodes : Slice graph.Node) :
  Result structure.inputs.Votes
  := do
  let votes ← structure.inputs.Votes.new
  let iter ← core.slice.Slice.iter nodes
  structure.inputs.Facts.tally_loop iter self arena scopes id votes

def structure.inputs.Facts.reorder_inputs
  (self : structure.Facts) (arena : graph.Graph) (scopes : scope.Scopes)
  (id : graph.Instance) :
  Result structure.Facts
  := do
  let s ← structure.Facts.summary self id
  let s1 := alloc.vec.Vec.deref s.detected
  let votes ← structure.inputs.Facts.tally self arena scopes id s1
  let certain ← structure.inputs.Facts.movable self arena scopes id
  let (self1, certain1) ←
    if certain
    then
      do
      let b ←
        if self.spreads
        then
          do
          let other ←
            structure.order.Facts.arranged self arena scopes id true
          let s2 := alloc.vec.Vec.deref other
          let v ← structure.inputs.Facts.tally self arena scopes id s2
          structure.inputs.Votes.agrees votes v
        else ok certain
      ok (self, b)
    else ok (self, certain)
  let votes1 ←
    if certain1
    then structure.inputs.Votes.reorder votes
    else ok votes
  let inputs ← structure.inputs.Votes.chosen votes1
  let (s2, edit_back) ← structure.Facts.edit self1 id
  ok (edit_back { s2 with inputs })

@[rust_loop]
def structure.inputs.Facts.detect_loop
  (iter : core.slice.iter.Iter structure.inputs.Vote) (scopes : scope.Scopes)
  (id : graph.Instance) (changes : structure.solve.Changes) :
  Result (scope.Scopes × structure.solve.Changes)
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (scopes, changes)
  | some vote =>
    if vote.waiting
    then structure.inputs.Facts.detect_loop iter1 scopes id changes
    else
      let b := core.option.Option.is_none vote.first
      if b
      then
        let (b1, scopes1) ← scope.Scopes.exclude scopes id vote.name
        if b1
        then
          structure.inputs.Facts.detect_loop iter1 scopes1 id
            { changes with changed := true }
        else structure.inputs.Facts.detect_loop iter1 scopes1 id changes
      else structure.inputs.Facts.detect_loop iter1 scopes id changes
partial_fixpoint

def structure.inputs.Facts.detect
  (self : structure.Facts) (arena : graph.Graph) (scopes : scope.Scopes)
  (id : graph.Instance) (changes : structure.solve.Changes) :
  Result (structure.Facts × scope.Scopes × structure.solve.Changes)
  := do
  let s ← structure.Facts.summary self id
  if s.complete
  then ok (self, scopes, changes)
  else
    let votes ← structure.inputs.Facts.votes self arena scopes id
    let s1 := alloc.vec.Vec.deref votes.values
    let iter ← core.slice.Slice.iter s1
    let (scopes1, changes1) ←
      structure.inputs.Facts.detect_loop iter scopes id changes
    let undecided ← structure.inputs.Votes.unknown votes
    let inputs ← structure.inputs.Votes.chosen votes
    let complete ← alloc.vec.Vec.is_empty undecided
    let (summary, edit_back) ← structure.Facts.edit self id
    let (changes2, summary1) ←
      if complete
      then ok ({ changes1 with changed := true }, summary)
      else
        do
        let i := alloc.vec.Vec.len inputs
        let i1 := alloc.vec.Vec.len summary.inputs
        let c ←
          if i != i1
          then ok { changes1 with changed := true }
          else ok changes1
        ok (c, summary)
    let b ← alloc.vec.Vec.is_empty inputs
    let self1 :=
      edit_back
        { summary1 with inputs, undecided, complete, has_input := (¬ b) }
    let scopes2 ←
      structure.inputs.Facts.publish_inputs self1 arena scopes1 id
    ok (self1, scopes2, changes2)

def signature.complete
  (arena : graph.Graph) (scopes : scope.Scopes) (facts : structure.Facts)
  (map : overlay.Map) (result : signature.Selection) (meter : budget.Meter) :
  Result (graph.Graph × signature.Selection × budget.Meter)
  := do
  let result1 ← signature.Selection.reopen result arena
  if facts.settled
  then
    let b := core.option.Option.is_some meter.failure
    if b
    then ok (arena, result1, meter)
    else
      let (s, arena1, meter1) ←
        signature.equations.System.analyze result1.system arena scopes facts
          meter
      let result2 ← signature.Selection.prepare { result1 with system := s }
      let b1 := core.option.Option.is_none meter1.failure
      let (arena2, result3, meter2) ←
        if b1
        then
          do
          let (result4, arena3, meter3) ←
            signature.select.Selection.select result2 arena1 scopes facts map
              meter1
          let b2 ← signature.Selection.refused result4 0#usize
          if b2
          then ok (arena3, result4, meter3)
          else
            let b3 := core.option.Option.is_none meter3.failure
            if b3
            then
              signature.prepare_rewrite arena3 scopes facts map result4 meter3
            else ok (arena3, result4, meter3)
        else ok (arena1, result2, meter1)
      let b2 := core.option.Option.is_none meter2.failure
      ok (arena2, { result3 with finished := b2 }, meter2)
  else ok (arena, result1, meter)

end katlang_kernel.planned
