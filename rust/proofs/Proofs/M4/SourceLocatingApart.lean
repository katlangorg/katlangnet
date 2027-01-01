import Proofs.M4.SourceLocatingArea
import Proofs.M4.SourceLocatingLoaded
import Proofs.M4.SourceLocatingCopies
import Proofs.M4.SourceScheduledResolutionCarried
import Proofs.M4.SourceReachedSettlementMarks

/-! The open targets of the ordered bodies stand apart from all other recorded
expressions. An open target has its body as its only holder, and the operand of
a Grace has that Grace as its only holder. So no row and no operand of another
expression leads to them. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel Ownership
open SourceSettling (Placed Sole Built)
open SourceScheduledResolution (Homed)
open SourceImage.Discovery (Job)

/-- An open target of an ordered body. -/
def Opens (b : graph.Graph) (s : scope.Scopes) (n : graph.Node) : Prop :=
  ∃ i ∈ s.order.val, ∃ x v, b.bodies.val[i.val]? = some x ∧ b.rows.val[x.opens.val]? = some v ∧
    n ∈ v.val

/-- An open target, or the operand of a Grace that is one. -/
def Targeted (b : graph.Graph) (s : scope.Scopes) (n : graph.Node) : Prop :=
  Opens b s n ∨ ∃ (m : graph.Node) (e : graph.Expression) (l r : Usize), Opens b s m ∧
    b.nodes.val[m.val]? = some e ∧ e.term = .Grace n l r

/-- A recorded expression that no body opens. -/
def Free (b : graph.Graph) (s : scope.Scopes) (n : graph.Node) : Prop :=
  Placed s n ∧ ¬Targeted b s n

/-- What separates the open targets from the rest of the recorded expressions. -/
structure Parted (b : graph.Graph) (s : scope.Scopes) : Prop where
  placed : ∀ n, Targeted b s n → Placed s n
  free : Closed b s (Free b s)
  grace : ∀ n e c l r, Targeted b s n → b.nodes.val[n.val]? = some e → e.term = .Grace c l r →
    Targeted b s c
  rows : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l →
    ∀ r ∈ l.written.val, Free b s r.value
  starts : ∀ i ∈ s.order.val, ∃ a v, b.bodies.val[i.val]? = some a ∧
    b.rows.val[a.opens.val]? = some v ∧ ∀ z ∈ v.val, Targeted b s z

variable {g : graph.Graph} {F : Nat → Prop} {one two : graph.Instance → Prop}
  {here there side : graph.Node → Prop} {home : graph.Node → Option graph.Instance}
  {up : graph.Node → Option Job} {write : graph.Instance → Option graph.Member}

private theorem position {es : List Address} {term : graph.Term} {k : graph.Node}
    (ordered : children g term = some es) (hit : (k,.inr .Fallback) ∈ es) :
    ∃ n nameId site args, term = .Dot n nameId site args k := by
  cases term
  case Dot a b c args f =>
    cases args
    · simp [children] at ordered
      subst es
      simp [tagged] at hit
      subst k
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ordered
    simp [tagged,arguments] at hit
    subst k
    exact ⟨_,_,_,_,rfl⟩
  case Capture | List | Call | Select | Comparison =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ordered
    simp [tagged,arguments] at hit
  all_goals
    simp [children] at ordered
    subst es
    simp [tagged] at hit

/-- Both parts of the program together are closed under the scope builder. -/
private theorem shared (homes : Homed g one here home) (sole : Sole g two there side up write)
    (far : Aloof g F) :
    Area g (fun i => one i ∧ two i) (fun n => here n ∧ (there n ∨ side n ∧ F n.val))
      (fun n => home n = none ∧ ∃ j, up n = some (.body j)) := by
  constructor
  · rintro i ⟨left,right⟩
    obtain ⟨a,read,stead⟩ := homes.body i left
    obtain ⟨_,again,rooted⟩ := sole.body i right
    cases Option.some.inj (read.symm.trans again)
    refine ⟨a,read,?_,?_,fun kind x hit => ⟨stead.arms kind x hit,rooted.arms kind x hit⟩,
      fun m hit => ?_⟩
    · obtain ⟨v,at_,_,blank,all⟩ := stead.opens
      obtain ⟨_,same,more⟩ := rooted.opens
      cases Option.some.inj (at_.symm.trans same)
      exact ⟨v,at_,blank,fun n hit => ⟨(all n hit).1,.inl (more n hit)⟩⟩
    · obtain ⟨v,at_,all⟩ := stead.output
      obtain ⟨_,same,_,more⟩ := rooted.output
      cases Option.some.inj (at_.symm.trans same)
      exact ⟨v,at_,fun n hit =>
        ⟨⟨(all n hit).1,.inl (more n hit).1⟩,(all n hit).2,_,(more n hit).2⟩⟩
    have kind : a.kind ≠ .Family := fun kind => by
      rw [rooted.family kind] at hit
      cases hit
    obtain ⟨p,at_,inside⟩ := stead.members kind m hit
    obtain ⟨_,same,more,_⟩ := rooted.members m hit
    cases Option.some.inj (at_.symm.trans same)
    exact ⟨p,at_,inside,more⟩
  rintro n ⟨left,right⟩
  obtain ⟨e,xs,read,parts,all,blocks⟩ := homes.node n left
  refine ⟨e,xs,read,parts,fun x hit => ⟨(all x hit).1,?_⟩,fun i form => ⟨blocks i form,?_⟩⟩
  · rcases right with real | ⟨aside,low⟩
    · obtain ⟨_,_,again,same,_,each,_⟩ := sole.node n real
      cases Option.some.inj (read.symm.trans again)
      cases Option.some.inj (parts.symm.trans same)
      by_cases fall : x.2 = .inr .Fallback
      · obtain ⟨c,p⟩ := x
        cases fall
        obtain ⟨m,k,s,y,form⟩ := position parts hit
        exact .inr ⟨(each _ hit).1 rfl,far.dots e (List.mem_of_getElem? read) m k s y c form⟩
      exact .inl ((each x hit).2 fall).1
    obtain ⟨_,again,shape⟩ := sole.side n aside
    cases Option.some.inj (read.symm.trans again)
    rcases shape with ⟨k,form⟩ | ⟨o,l,r,form,deeper⟩ <;> rw [form] at parts <;>
      cases Option.some.inj parts
    · cases hit
    cases List.mem_singleton.mp hit
    exact .inr ⟨deeper,far.graces n.val e o l r low read form⟩
  rcases right with real | ⟨aside,_⟩
  · obtain ⟨_,_,again,_,_,_,more⟩ := sole.node n real
    cases Option.some.inj (read.symm.trans again)
    exact more i form
  obtain ⟨_,again,shape⟩ := sole.side n aside
  cases Option.some.inj (read.symm.trans again)
  rcases shape with ⟨k,other⟩ | ⟨o,l,r,other,_⟩ <;> cases form.symm.trans other

/-- The open targets of a settled program stand apart. -/
theorem settled_parted {l : Loaded} {a : Analysis} {s f k m}
    (state : Schedule.Settled l a s f k m) : Parted a.program s := by
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  have shape := SourceScheduledResolution.shape_of_names SourceScheduledResolution.open_names
  obtain ⟨_,_,_,_,_,_,built,_⟩ := SourceSettling.settled_built state
  obtain ⟨same,entry,_⟩ : a.program = l.program ∧ a.root = l.root ∧ a.prelude = l.prelude := by
    obtain ⟨_,start⟩ := state.start
    exact SourceSettling.begin_fields start
  obtain ⟨one,here,home,homes,first⟩ :=
    SourceScheduledResolution.input_homed actions shape state.input
  obtain ⟨two,there,side,up,write,sole,second⟩ := SourceSettling.input_sole actions state.input
  obtain ⟨F,far⟩ := Stock.input_aloof actions state.input
  have marks := (SourceReachedSettlement.Marks.input_ledger actions state.input).1
  rw [← same] at homes sole far marks
  have within := settled_within state (shared homes sole far) fun i eq =>
    ⟨first i (entry.symm.trans eq),second i (entry.symm.trans eq)⟩
  -- The home of an open target is its body, and its expression belongs to the part.
  have housed : ∀ n, Opens a.program s n → there n ∧ (∃ i, home n = some i) ∧
      Clear a.program F n := by
    rintro n ⟨i,hit,x,v,read,row,mem⟩
    obtain ⟨left,right⟩ := within.bodies i hit
    obtain ⟨_,again,stead⟩ := homes.body i left
    obtain ⟨_,also,rooted⟩ := sole.body i right
    cases Option.some.inj (read.symm.trans again)
    cases Option.some.inj (read.symm.trans also)
    obtain ⟨_,at_,_,_,all⟩ := stead.opens
    cases Option.some.inj (row.symm.trans at_)
    obtain ⟨_,at_,more⟩ := rooted.opens
    cases Option.some.inj (row.symm.trans at_)
    obtain ⟨_,at_,clear⟩ := far.opens x (List.mem_of_getElem? read)
    cases Option.some.inj (row.symm.trans at_)
    exact ⟨more n mem,⟨i,(all n mem).2⟩,clear n mem⟩
  -- The operand of an opened Grace has that Grace as its holder and does not stand aside.
  have held : ∀ (m n : graph.Node) e l r, Opens a.program s m →
      a.program.nodes.val[m.val]? = some e → e.term = .Grace n l r →
      up n = some (.row m) ∧ ¬F n.val := by
    intro m n e l r open_ read form
    obtain ⟨real,_,_,clear⟩ := housed m open_
    obtain ⟨_,_,again,parts,_,each,_⟩ := sole.node m real
    cases Option.some.inj (read.symm.trans again)
    rw [form] at parts
    cases Option.some.inj parts
    exact ⟨((each _ List.mem_cons_self).2 nofun).2,(clear e n l r read form).2⟩
  have placed : ∀ n, Targeted a.program s n → Placed s n := by
    rintro n (⟨i,hit,x,v,read,row,mem⟩ | ⟨m,e,l,r,⟨i,hit,x,v,read,row,mem⟩,at_,form⟩)
    · exact within.opens i hit x v read row n mem
    refine built.parts m e _ (within.opens i hit x v read row m mem) at_ (by rw [form]; rfl) _
      List.mem_cons_self
  refine ⟨placed,⟨fun n ok => ok.1,?_⟩,?_,?_,?_⟩
  · rintro n e es ⟨seen,free⟩ read parts x hit
    refine ⟨built.parts n e es seen read parts x hit,?_⟩
    obtain ⟨left,right⟩ := within.nodes n seen
    obtain ⟨_,_,again,order,all,_⟩ := homes.node n left
    cases Option.some.inj (read.symm.trans again)
    cases Option.some.inj (parts.symm.trans order)
    rintro (open_ | ⟨m,e',l,r,open_,at_,form⟩)
    · obtain ⟨_,⟨i,eq⟩,_⟩ := housed _ open_
      cases eq.symm.trans (all x hit).2
    obtain ⟨holder,clear⟩ := held m x.1 e' l r open_ at_ form
    rcases right with real | ⟨aside,low⟩
    · obtain ⟨_,_,again,same,_,each,_⟩ := sole.node n real
      cases Option.some.inj (read.symm.trans again)
      cases Option.some.inj (parts.symm.trans same)
      by_cases fall : x.2 = .inr .Fallback
      · obtain ⟨c,p⟩ := x
        cases fall
        obtain ⟨m,k,s,y,form⟩ := position parts hit
        exact clear (far.dots e (List.mem_of_getElem? read) m k s y c form)
      cases Job.row.inj (Option.some.inj (((each x hit).2 fall).2.symm.trans holder))
      exact free (.inl open_)
    obtain ⟨_,again,shape⟩ := sole.side n aside
    cases Option.some.inj (read.symm.trans again)
    rcases shape with ⟨k,plain⟩ | ⟨o,x',y',wrap,_⟩
    · rw [plain] at parts
      cases Option.some.inj parts
      cases hit
    rw [wrap] at parts
    cases Option.some.inj parts
    cases List.mem_singleton.mp hit
    exact clear (far.graces n.val e o x' y' low read wrap)
  · rintro n e c l r (open_ | ⟨m,e',x,y,open_,at_,form'⟩) read form
    · exact .inr ⟨n,e,l,r,open_,read,form⟩
    obtain ⟨_,_,also,plain⟩ := marks e' (List.mem_of_getElem? at_) n x y form'
    cases Option.some.inj (read.symm.trans also)
    cases form.symm.trans plain
  · intro i l' read r hit
    obtain ⟨free,j,owner⟩ := within.rows i l' read r hit
    refine ⟨built.rows l' (List.mem_of_getElem? read) r hit,?_⟩
    rintro (open_ | ⟨m,e,l,r',open_,at_,form⟩)
    · obtain ⟨_,⟨i,eq⟩,_⟩ := housed _ open_
      cases eq.symm.trans free
    cases owner.symm.trans (held m _ e l r' open_ at_ form).1
  intro i hit
  obtain ⟨left,_⟩ := within.bodies i hit
  obtain ⟨x,read,stead⟩ := homes.body i left
  obtain ⟨v,row,_⟩ := stead.opens
  exact ⟨x,v,read,row,fun z mem => .inl ⟨i,hit,x,v,read,row,mem⟩⟩

end RustM4.Configured.SourceLocating
