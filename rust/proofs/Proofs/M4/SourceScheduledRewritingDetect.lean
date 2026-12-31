import Proofs.M4.SourceScheduledRewritingChildren

/-! Detect one recorded expression. The facts and the site are looked up for
the loaded expression, and the new form gets at most two expressions, one row
and one chain. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution (Whole truly)
open Host.Storage (TermAddress)

/-- What the detection reads beside the program. -/
structure Known (b : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) : Prop where
  ground : Ground b s 302
  held : Held b f
  uses : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, Whole b n
  owners : ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) →
    r.owner.val < b.bodies.val.length
  names : ∀ x ∈ f.summaries.val, ∀ n, x.naming = some n → Written b n
  recovered : Aligned f.recovered ∧ ∀ m ∈ f.recovered.entries.val, m.val < b.members.val.length
  short : ∀ r ∈ b.rows.val, r.val.length < Usize.max

/-- The expression is recorded at some level. -/
def Used (s : scope.Scopes) (n : graph.Node) : Prop := ∃ l ∈ s.levels.val, n ∈ l.occurrences.val

/-- A loaded place starts from itself, a new one from a recorded expression. -/
def Source (b : graph.Graph) (s : scope.Scopes) (i : Nat) (o : overlay.Origin) : Prop :=
  ∀ n, o = .Written n → (n.val = i ∧ i < b.nodes.val.length) ∨ Used s n

/-- The table of names has room for `j` more entries. -/
structure Named (b : graph.Graph) (j : Nat) (m : overlay.Map) : Prop where
  aligned : Aligned m.named
  written : ∀ n ∈ m.named.entries.val, Written b n
  room : m.named.entries.val.length + j ≤ Usize.max

variable {b g h k : graph.Graph} {m u v : overlay.Map} {n : graph.Node} {s : scope.Scopes}
  {f : «structure».Facts} {Q : Nat → overlay.Origin → Prop} {x y i r c j d : Nat}

/-- An expression keeps its depth in a longer program. -/
theorem Under.tall (a : Under g h) {n : graph.Node} (t : Tall g d n) : Tall h d n := by
  have names : h.names.words.val.length = g.names.words.val.length := by rw [a.stable.names]
  have bodies := a.count
  induction t with
  | intro read _ _ member words block grace dot =>
    exact .intro (a.read read) grace dot (fun m k x o c eq => names ▸ member m k x o c eq)
      (fun k eq => names ▸ words k eq) (fun i eq => bodies ▸ block i eq)

theorem Under.written (a : Under g h) {n : graph.Node} (t : Written g n) : Written h n := a.tall t

/-- A new expression appended by hand, with a chosen origin. -/
theorem State.spread (p : State Q b x y m g (i+1) r c) {z : graph.Node}
    (low : z.val < g.nodes.val.length) {l : graph.Member}
    (origin : Q g.nodes.val.length (.Spread l)) :
    overlay.Map.spread m g z l ⦃ o u w => o.val < w.nodes.val.length ∧ State Q b x y u w i r c ∧
      Moves m g u w ⦄ := by
  obtain ⟨e,read,run⟩ := expr_known low
  have room := p.left.nodes
  have small := p.left.small.1
  have size := p.placed.length
  obtain ⟨ns,push,nodes⟩ := RustM2.push g.nodes ⟨.Spread z none,e.site,e.site⟩ (by omega)
  obtain ⟨ps,put,places⟩ := RustM2.push m.places (⟨.Spread l,alloc.vec.Vec.len g.nodes,
    alloc.vec.Vec.len g.nodes,.Pending,false,none⟩ : overlay.Place) (by omega)
  have last : (alloc.vec.Vec.len g.nodes).val < ns.val.length := by simp [nodes]
  obtain ⟨next,move⟩ := p.push nodes places (.ordinary low) origin ⟨last,last⟩ nofun
  have same : alloc.vec.Vec.len g.nodes = alloc.vec.Vec.len m.places := by
    apply UScalar.eq_of_val_eq
    simp [size]
  unfold overlay.Map.spread graph.Graph.expression overlay.Map.associate
  rw [run,bind_ok]
  simp only [push,bind_ok,uncurry_apply_pair]
  simp only [same,bne_self_eq_false,Bool.false_eq_true,not_false_eq_true,massert_True,bind_ok]
  rw [← same,put]
  simp only [bind_ok]
  exact returns (x := (_,{m with places := ps},{g with nodes := ns})) rfl ⟨last,next,move⟩

private theorem lowered_loop (p : State Q b x y m g i r c) :
    ∀ (xs : List graph.Node) (it : core.slice.iter.Iter graph.Node)
      (list : alloc.vec.Vec graph.Node), Rest it xs → (∀ j ∈ xs, j.val < g.nodes.val.length) →
      (∀ j ∈ list.val, j.val < g.nodes.val.length) → list.val.length + xs.length ≤ Usize.max →
      overlay.Map.lowered_loop it m list ⦃ w => (∀ j ∈ w.val, j.val < g.nodes.val.length) ∧
        w.val.length = list.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it list pending _ all _
    rw [overlay.Map.lowered_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨all,rfl⟩
  | cons z zs ih =>
    intro it list pending low all room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [overlay.Map.lowered_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [List.length_cons] at room
    refine via _ (p.output (low z List.mem_cons_self)) (fun o ok => ?_)
    obtain ⟨w,push,eq⟩ := RustM2.push list o (by omega)
    rw [push,bind_ok]
    obtain ⟨e,run,good,size⟩ := finishes (ih next w later
      (fun j hit => low j (List.mem_cons_of_mem _ hit)) (by
        intro j hit
        rw [eq,List.mem_append,List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact all j hit
        · exact ok) (by simp [eq]; omega))
    refine returns run ⟨good,?_⟩
    simp only [size,eq,List.length_append,List.length_cons,List.length_nil]
    omega

/-- A call of the fallback in place of a dot. -/
theorem State.lowered (p : State Q b x y m g (i+2) (r+1) c) (low : n.val < g.nodes.val.length)
    (origin : ∀ j p, m.places.val[n.val]? = some p → g.nodes.val.length ≤ j → Q j p.origin)
    {l : graph.Member} (free : Q g.nodes.val.length (.Spread l)) {z w : graph.Node}
    (one : z.val < g.nodes.val.length) (two : w.val < g.nodes.val.length) {o : Option graph.Rows}
    (three : ∀ q ∈ o, ∃ v, g.rows.val[q.val]? = some v ∧ v.val.length < Usize.max) :
    overlay.Map.lowered m g n l z w o ⦃ o u z => o.val < z.nodes.val.length ∧
      State Q b x y u z i r c ∧ Moves m g u z ⦄ := by
  unfold overlay.Map.lowered
  refine via _ (p.output two) (fun callee inside => ?_)
  refine via _ (p.output one) (fun target within => ?_)
  obtain ⟨⟨new,u,g1⟩,run,fresh,state,move⟩ := finishes (State.spread (i := i+1) p within free)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new graph.Node) new (by simp; scalar_tac)
  rw [push,bind_ok]
  have start : ∀ j ∈ v.val, j.val < g1.nodes.val.length := by
    intro j hit
    rw [eq] at hit
    simp at hit
    rw [hit]
    exact fresh
  have finish : ∀ list : alloc.vec.Vec graph.Node, (∀ j ∈ list.val, j.val < g1.nodes.val.length) →
      list.val.length + r ≤ y → (do
        let (args,arena2) ← graph.Graph.bundle g1 list
        overlay.Map.from u arena2 n (.Call callee args)) ⦃ o u z => o.val < z.nodes.val.length ∧
          State Q b x y u z i r c ∧ Moves m g u z ⦄ := by
    intro list all short
    obtain ⟨⟨args,g2⟩,run,a,next,change,nodes,_⟩ := finishes (state.row all short)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨⟨o',u',w'⟩,run,five,six,seven⟩ := finishes (next.from (n := n)
      (by rw [nodes]; exact move.low low) (by
        intro q read
        obtain ⟨q0,at_,_,_⟩ : ∃ q0, m.places.val[n.val]? = some q0 ∧ True ∧ True :=
          ⟨_,List.getElem?_eq_getElem (p.placed.length ▸ low),trivial,trivial⟩
        obtain ⟨q1,at',same,_⟩ := move.holds _ _ at_
        cases Option.some.inj (read.symm.trans at')
        rw [same,nodes]
        exact origin _ q0 at_ move.under.nodes.length_le) (t := .Call callee args)
      (.ordinary ⟨by rw [nodes]; exact move.low inside,a⟩))
    exact returns run ⟨five,six,(move.trans change).trans seven⟩
  cases o with
  | none =>
    have := state.left.rows
    exact finish v start (by simp [eq]; omega)
  | some q =>
    obtain ⟨row,read,few⟩ := three q rfl
    have here := move.under.row read
    unfold graph.Graph.bundle_items
    simp only [fetch,deref_val,here,bind_ok]
    refine via (fun it => Rest it row.val) (iter_runs row) (fun it pending => ?_)
    have wide := state.left.wide row (List.mem_of_getElem? here)
    refine via _ (lowered_loop state row.val it v pending
      (state.inside.rows row (List.mem_of_getElem? here)) start (by simp [eq]; omega))
      (fun list ok => finish list ok.1 (by
        have size := ok.2
        have one : v.val.length = 1 := by simp [eq]
        omega))

/-- Where a missing member leads. Only the name behind the fallback is read. -/
theorem State.fallback_site (p : State Q b x y m g i r c) (q : Ground b s d)
    {o : graph.Instance} (inside : o.val < b.bodies.val.length) (at_ : Written b n) :
    overlay.Map.fallback_site m g s o n ⦃ _o => True ⦄ := by
  unfold overlay.Map.fallback_site
  refine via _ (p.output ((p.under.written at_).low)) (fun z low => ?_)
  obtain ⟨e,_,run⟩ := expr_known low
  rw [run,bind_ok]
  cases e.term <;> try exact returns rfl trivial
  dsimp only
  refine via _ (binding_runs q inside _) (fun o _ => ?_)
  cases o with
  | none => exact returns rfl trivial
  | some b =>
    dsimp only
    cases b.capture.record <;> try exact returns rfl trivial
    dsimp only
    refine via _ (plain_runs (p.under.written at_)) (fun _ _ => ?_)
    split <;> exact returns rfl trivial

/-- One dot. -/
theorem State.edge (p : State (Source b s) b x y m g (i+2) (r+1) (c+1)) (q : Known b s f)
    (use : Used s n) :
    overlay.Map.detect_edge m g f s n ⦃ o u z => o.val < z.nodes.val.length ∧
      State (Source b s) b x y u z i r c ∧ Moves m g u z ⦄ := by
  obtain ⟨l,mem,hit⟩ := use
  have whole := q.uses l mem n hit
  have at_ := whole.written
  obtain ⟨e,read,sound⟩ := at_.sound
  have later := p.under.read read
  have low : n.val < g.nodes.val.length := (List.getElem?_eq_some_iff.mp later).choose
  have run : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr later
  have origin : ∀ j p, m.places.val[n.val]? = some p → g.nodes.val.length ≤ j →
      Source b s j p.origin := by
    intro j w read _ z eq
    rcases p.placed.origins _ _ read z eq with ⟨same,_⟩ | used
    · cases UScalar.eq_of_val_eq same
      exact .inr ⟨l,mem,hit⟩
    · exact .inr used
  have idle := p.weaken (Nat.le_add_right i 2) (Nat.le_succ r) (Nat.le_succ c)
  unfold overlay.Map.detect_edge
  rw [run,bind_ok]
  cases form : e.term <;> dsimp only <;> try exact returns rfl ⟨low,idle,.refl m g⟩
  rename_i recv word site args fall
  obtain ⟨one,two⟩ := whole.receiver read form
  have term := p.inside.terms e (List.mem_of_getElem? later)
  rw [form] at term
  cases term with | ordinary term => ?_
  obtain ⟨a1,a2,a3,a4⟩ := term
  refine via _ (reference_runs q.held at_) (fun sel ok => ?_)
  obtain ⟨_,good⟩ := ok
  cases sel.lowered with
  | some l' =>
    dsimp only
    obtain ⟨⟨o,u,z⟩,run,a,state,move⟩ := finishes (State.lowered (n := n) p low origin (l := l')
      (fun z eq => by cases eq) a1 a3 (o := args) (fun w hit => by
        obtain ⟨es,parts⟩ := whole.parts read
        cases hit
        rw [form] at parts
        obtain ⟨v,at',_⟩ := Option.map_eq_some_iff.mp parts
        exact ⟨v,p.under.row at',q.short v (List.mem_of_getElem? at')⟩))
    exact returns run ⟨a,state.weaken le_rfl le_rfl (Nat.le_succ c),move⟩
  | none =>
    dsimp only
    obtain ⟨⟨o,u,z⟩,run,a,state,move⟩ := finishes (State.children (n := n) (i := i)
      (p.weaken (by omega) le_rfl le_rfl) low (fun w read => origin _ w read le_rfl))
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (site_reads s n) (fun w known => ?_)
    cases w with
    | none => exact returns rfl ⟨a,state,move⟩
    | some w =>
      have owner : w.owner.val < b.bodies.val.length := by
        apply q.owners n w
        cases at' : s.sites.val[n.val]? with
        | none => rw [at'] at known; cases known
        | some o => rw [at'] at known; simpa using known.symm
      dsimp only
      split
      · exact returns rfl ⟨a,state,move⟩
      have known := good.route
      refine via (fun t => Routed b t) (by
        cases route : sel.route <;> rw [route] at known <;> dsimp only <;>
          first
          | exact missed_runs f word _
          | exact returns rfl known) (fun t routed => ?_)
      refine via _ (reference_runs q.held one.written) (fun prov _ => ?_)
      have side : ∀ (u : overlay.Map) (z : graph.Graph), State (Source b s) b x y u z i r c →
          overlay.Map.fallback_site u z s w.owner fall ⦃ _o => True ⦄ :=
        fun u z ok => ok.fallback_site q.ground owner two.written
      refine via (fun _ => True) (by cases t <;> exact returns rfl trivial) (fun b1 _ => ?_)
      refine via (fun t : _ × _ => Routed b t.1) ?_ (fun t routed => ?_)
      · split
        · refine via (fun _ => True) (by cases prov.receiver <;> exact returns rfl trivial)
            (fun b2 _ => ?_)
          split
          · refine via _ (side u z state) (fun _ _ => ?_)
            exact returns rfl routed
          · refine via (fun w : _ × _ => Routed b w.1) (by
              cases t <;> dsimp only <;> try exact returns rfl routed
              refine via (fun _ => True) (by split <;> exact returns rfl trivial) (fun _ _ => ?_)
              exact returns rfl routed) (fun w routed => ?_)
            obtain ⟨w1,w2⟩ := w
            simp only [uncurry_apply_pair]
            refine via (fun _ => True) (by
              split
              · split
                · exact side u z state
                · exact returns rfl trivial
              · exact returns rfl trivial) (fun _ _ => ?_)
            exact returns rfl routed
        · exact returns rfl routed
      · obtain ⟨t1,t2⟩ := t
        simp only [uncurry_apply_pair]
        refine via _ (state.stamp (n := o) (route := t1) (o := t2) (by
          intro q eq
          have : Routed b t1 := routed
          rw [eq] at this
          exact this)) (fun u' ok => ?_)
        exact returns rfl ⟨a,ok.1,move.trans ok.2⟩

/-- One recorded expression. -/
theorem State.detector (p : State (Source b s) b x y m g (i+2) (r+1) (c+1)) (q : Known b s f)
    (use : Used s n) :
    overlay.Map.detector m g f s n ⦃ o u z => o.val < z.nodes.val.length ∧
      State (Source b s) b x y u z i r c ∧ Moves m g u z ⦄ := by
  have known := use
  obtain ⟨l,mem,hit⟩ := known
  have at_ := (q.uses l mem n hit).written
  obtain ⟨e,read,sound⟩ := at_.sound
  have later := p.under.read read
  have low : n.val < g.nodes.val.length := (List.getElem?_eq_some_iff.mp later).choose
  have run : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr later
  have origin : ∀ p, m.places.val[n.val]? = some p → Source b s g.nodes.val.length p.origin := by
    intro w read z eq
    rcases p.placed.origins _ _ read z eq with ⟨same,_⟩ | used
    · cases UScalar.eq_of_val_eq same
      exact .inr ⟨l,mem,hit⟩
    · exact .inr used
  have copy : overlay.Map.children m g n ⦃ o u z => o.val < z.nodes.val.length ∧
      State (Source b s) b x y u z i r c ∧ Moves m g u z ⦄ :=
    State.children (i := i) (p.weaken (by omega) le_rfl le_rfl) low origin
  unfold overlay.Map.detector
  rw [run,bind_ok]
  cases form : e.term <;> dsimp only <;> try exact copy
  case Dot => exact p.edge q use
  rename_i word
  rw [form] at sound
  have bound : overlay.Map.from m g n (.Parameter word) ⦃ o u z => o.val < z.nodes.val.length ∧
      State (Source b s) b x y u z i r c ∧ Moves m g u z ⦄ := by
    obtain ⟨⟨o,u,z⟩,run,a,state,move⟩ := finishes (State.from (i := i+1) p low origin
      (t := .Parameter word) (.ordinary (by
        change word.val < g.names.words.val.length
        rw [p.under.stable.names]
        exact sound)))
    exact returns run ⟨a,state.weaken (Nat.le_succ i) (Nat.le_succ r) (Nat.le_succ c),move⟩
  refine via _ (truly (reference_runs q.held at_)) (fun sel _ => ?_)
  refine via (fun _ => True) (by cases sel.resolution <;> exact returns rfl trivial) (fun b1 _ => ?_)
  split
  · refine via _ (truly (site_reads s n)) (fun w _ => ?_)
    refine via (fun _ => True) (by
      cases w <;> dsimp only
      · exact returns rfl trivial
      · split <;> exact returns rfl trivial) (fun b2 _ => ?_)
    split
    · refine via (fun _ => True) (by cases sel.open <;> exact returns rfl trivial) (fun b3 _ => ?_)
      split
      · exact bound
      · exact copy
    · exact bound
  · exact copy

end RustM4.Configured.SourceScheduledRewriting
