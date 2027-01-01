import Proofs.M4.SourceAnsweringAway
import Proofs.M4.SourceAnsweringTargets
import Proofs.M4.SourceLocatingApart

/-! The scope builder gives every node on the path of an open target to the
body that opens it. It visits the targets with the owner of their body, and
passes this owner to the receivers. No other expression leads to them. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas.Std katlang_kernel Ownership SourceScheduledSettlement
open SourceSettling (Placed Seen Sole Built)
open SourceScheduledResolution (Homed)
open SourceLocating (Yard Area)
open SourceImage.Discovery (Job)

/-- What separates the targets from the rows and the operands. `holds x n` says that
only `x` leads to `n`. -/
private structure Track (g : graph.Graph) (B : graph.Instance → Prop) (P Q : graph.Node → Prop)
    (home : graph.Node → Option graph.Instance) (holds : graph.Node → graph.Node → Prop) :
    Prop where
  area : Area g B P Q
  opens : ∀ (i : graph.Instance) a v, B i → g.bodies.val[i.val]? = some a →
    g.rows.val[a.opens.val]? = some v → ∀ n ∈ v.val, home n = some i
  rows : ∀ n, Q n → home n = none ∧ ∀ x, ¬holds x n
  parts : ∀ (n : graph.Node) e xs, P n → g.nodes.val[n.val]? = some e →
    children g e.term = some xs → ∀ x ∈ xs, home x.1 = none ∧ ∀ y, holds y x.1 → y = n

variable {g : graph.Graph} {p : prelude.Prelude} {s t u : scope.Scopes}
  {B : graph.Instance → Prop} {P Q : graph.Node → Prop}
  {home : graph.Node → Option graph.Instance} {holds : graph.Node → graph.Node → Prop}
  {i : graph.Instance} {n : graph.Node}

/-- The level of a body has recorded an expression. -/
private def Kept (s : scope.Scopes) (i : graph.Instance) (n : graph.Node) : Prop :=
  ∃ l, s.levels.val[i.val]? = some l ∧ n ∈ l.occurrences.val

/-- The site of a target belongs to its body. Any other expression shares the owner of the
only expression that leads to it. -/
private abbrev Lane (home : graph.Node → Option graph.Instance)
    (holds : graph.Node → graph.Node → Prop) (s : scope.Scopes) (n : graph.Node)
    (r : scope.Occurrence) : Prop :=
  (∀ i, home n = some i → r.owner = i ∧ r.in_open = true) ∧
    ∀ x, home n = none → holds x n → ∃ q, s.sites.val[x.val]? = some (some q) ∧
      q.owner = r.owner ∧ q.in_open = r.in_open

private def Due (B : graph.Instance → Prop) (P : graph.Node → Prop)
    (home : graph.Node → Option graph.Instance) (holds : graph.Node → graph.Node → Prop)
    (s : scope.Scopes) : scope.Task → Prop
  | .Enter e => B e.body
  | .Visit n r => P n ∧ Lane home holds s n r
  | .Children n r _ => P n ∧ ∃ q, s.sites.val[n.val]? = some (some q) ∧
      q.owner = r.owner ∧ q.in_open = r.in_open

private def Tour (home : graph.Node → Option graph.Instance)
    (holds : graph.Node → graph.Node → Prop) (s : scope.Scopes) : Prop :=
  ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) → Lane home holds s n r ∧
    Kept s r.owner n

private theorem Lane.later {r} (h : Lane home holds s n r)
    (keep : ∀ (x : graph.Node) q, s.sites.val[x.val]? = some (some q) →
      t.sites.val[x.val]? = some (some q)) : Lane home holds t n r :=
  ⟨h.1,fun x free up => (h.2 x free up).imp fun q hit => ⟨keep x q hit.1,hit.2⟩⟩

private theorem Due.later {x} (h : Due B P home holds s x)
    (keep : ∀ (x : graph.Node) q, s.sites.val[x.val]? = some (some q) →
      t.sites.val[x.val]? = some (some q)) : Due B P home holds t x := by
  cases x with
  | Enter => exact h
  | Visit => exact ⟨h.1,h.2.later keep⟩
  | Children => exact ⟨h.1,h.2.imp fun q hit => ⟨keep _ q hit.1,hit.2⟩⟩

private theorem consecutive {o : graph.Instance} {k : Nat} {xs : List graph.Node}
    {rs : List scope.Row} (rows : Consecutive o k xs rs) : ∀ r ∈ rs, r.value ∈ xs := by
  induction rows with
  | endAt => simp
  | next _ ih =>
    intro r hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih r hit)

private theorem woven (part : Area g B P Q) {o ns ms k m rs}
    (free : ∀ n ∈ ns, P n ∧ Q n) (rows : Woven g o ns ms k m rs) :
    (∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p ∧ B p.body) →
      ∀ r ∈ rs, P r.value ∧ Q r.value := by
  induction rows with
  | nil => simp
  | skip _ _ _ _ ih => exact fun all => ih fun m hit => all m (List.mem_cons_of_mem _ hit)
  | @holder m p a ms i j rows n row rhs member body _ stored tail _ ih =>
    intro all r hit
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact free _ (List.mem_of_mem_drop (List.mem_of_mem_take (consecutive tail r hit)))
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      obtain ⟨q,again,inside⟩ := all m List.mem_cons_self
      cases Option.some.inj (member.symm.trans again)
      obtain ⟨b,read,yard⟩ := part.body _ inside
      cases Option.some.inj (body.symm.trans read)
      obtain ⟨v,at_,each⟩ := yard.output
      obtain ⟨w,also,rfl⟩ := stored
      cases Option.some.inj (at_.symm.trans also)
      exact each x mem
    exact ih (fun m hit => all m (List.mem_cons_of_mem _ hit)) r hit

/-- A written row is an output of the body or of one of its holders. -/
private theorem written (part : Area g B P Q) (here : B i) {rs} (rows : Written g i rs) :
    ∀ r ∈ rs, P r.value ∧ Q r.value := by
  obtain ⟨b,read,yard⟩ := part.body i here
  obtain ⟨c,ns,k,left,right,again,⟨v,row,rfl⟩,mixed,tail,rfl⟩ := rows
  cases Option.some.inj (read.symm.trans again)
  obtain ⟨w,same,free⟩ := yard.output
  cases Option.some.inj (row.symm.trans same)
  intro r hit
  rcases List.mem_append.mp hit with hit | hit
  · exact woven part free mixed yard.members r hit
  exact free _ (List.mem_of_mem_drop (consecutive tail r hit))

/-- Entering a level changes no record. -/
private theorem entered {e a l outer jobs ts} (slot : Ownership.Fresh g s e a l outer ts)
    (registered : Ownership.Enrolled g p s e a l outer t jobs) (h : Kept s i n) : Kept t i n := by
  obtain ⟨v,w,cs,_,_,levels,_⟩ := registered.placed
  obtain ⟨k,read,hit⟩ := h
  unfold Kept
  rw [levels]
  by_cases one : i = container s e
  · subst one
    rw [List.getElem?_set_self (by
      rw [List.length_set]
      exact (List.getElem?_eq_some_iff.mp slot.ancestor).choose)]
    cases Option.some.inj (read.symm.trans slot.ancestor)
    exact ⟨_,rfl,hit⟩
  rw [List.getElem?_set_ne fun eq => one (UScalar.eq_of_val_eq eq.symm)]
  by_cases two : i = e.body
  · subst two
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot.level).choose]
    cases Option.some.inj (read.symm.trans slot.level)
    exact ⟨_,rfl,hit⟩
  rw [List.getElem?_set_ne fun eq => two (UScalar.eq_of_val_eq eq.symm)]
  exact ⟨k,read,hit⟩

/-- A visit records its expression with its owner and keeps every record. -/
private theorem recorded {r l} (here : s.levels.val[r.owner.val]? = some l)
    (record : Attached s n r l t) : Kept t r.owner n ∧ ∀ i m, Kept s i m → Kept t i m := by
  obtain ⟨v,added,levels⟩ := record.levels
  have low := (List.getElem?_eq_some_iff.mp here).choose
  constructor
  · refine ⟨_,by rw [levels,List.getElem?_set_self low],?_⟩
    change n ∈ v.val
    simp [added]
  intro i m old
  obtain ⟨k,read,hit⟩ := old
  unfold Kept
  rw [levels]
  by_cases one : i = r.owner
  · subst one
    rw [List.getElem?_set_self low]
    cases Option.some.inj (read.symm.trans here)
    refine ⟨_,rfl,?_⟩
    change m ∈ v.val
    simp [added,hit]
  rw [List.getElem?_set_ne fun eq => one (UScalar.eq_of_val_eq eq.symm)]
  exact ⟨k,read,hit⟩

private theorem advance {x ts us} (part : Track g B P Q home holds) (old : Tour home holds s)
    (due : ∀ y ∈ x :: ts, Due B P home holds s y) (event : Event g p s ts x u us) :
    Tour home holds u ∧ ∀ y ∈ us, Due B P home holds u y := by
  have first := due x List.mem_cons_self
  have rest : ∀ y ∈ ts, Due B P home holds s y := fun y hit => due y (List.mem_cons_of_mem _ hit)
  cases event with
  | shared | last | present => exact ⟨old,rest⟩
  | @child m e xs x pos r w w' read order index _ =>
    refine ⟨old,fun y hit => ?_⟩
    obtain ⟨e',xs',again,same,parts,_⟩ := part.area.node m first.1
    cases Option.some.inj (read.symm.trans again)
    cases Option.some.inj (order.symm.trans same)
    have mem := List.mem_of_getElem? index
    have good := parts _ mem
    have lane := part.parts m e xs first.1 read order _ mem
    have node : (address (x,pos)).1 = x := by cases pos <;> rfl
    rw [node] at good lane
    rcases List.mem_cons.mp hit with rfl | hit
    · refine ⟨good,fun i at_ => (by rw [lane.1] at at_; cases at_),fun y _ up => ?_⟩
      cases lane.2 y up
      exact first.2
    rcases List.mem_cons.mp hit with rfl | hit
    · exact first
    exact rest y hit
  | @occurrence m e l r _ next read free here bound record =>
    have low := (List.getElem?_eq_some_iff.mp free).choose
    obtain ⟨mine,keep⟩ := recorded here record
    have at_ : u.sites.val[m.val]? = some (some r) := by
      rw [record.sites,List.getElem?_set_self low]
    have stay : ∀ (x : graph.Node) q, s.sites.val[x.val]? = some (some q) →
        u.sites.val[x.val]? = some (some q) := by
      intro x q was
      have apart : m.val ≠ x.val := by
        intro eq
        rw [← eq,free] at was
        cases was
      rwa [record.sites,List.getElem?_set_ne apart]
    refine ⟨fun n q now => ?_,fun y hit => ?_⟩
    · by_cases same : n = m
      · subst same
        cases Option.some.inj (Option.some.inj (now.symm.trans at_))
        exact ⟨first.2.later stay,mine⟩
      rw [record.sites,List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)] at now
      obtain ⟨lane,kept⟩ := old n q now
      exact ⟨lane.later stay,keep _ n kept⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · unfold continues at bound
      split at bound
      · next b form =>
        obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp bound
        obtain ⟨e',_,again,_,_,blocks⟩ := part.area.node m first.1
        cases Option.some.inj (read.symm.trans again)
        have good := blocks b form
        unfold below
        split <;> exact good
      cases Option.some.inj bound
      exact ⟨first.1,r,at_,rfl,rfl⟩
    exact (rest y hit).later stay
  | @openLevel e a l outer _ jobs slot _ registered =>
    obtain ⟨v,w,cs,_,_,_,rows,work⟩ := registered.placed
    have body := slot.body
    obtain ⟨a',read,yard⟩ := part.area.body e.body first
    cases Option.some.inj (body.symm.trans read)
    have stay : ∀ (x : graph.Node) q, s.sites.val[x.val]? = some (some q) →
        u.sites.val[x.val]? = some (some q) := fun x q was => by rwa [registered.sites]
    refine ⟨fun n q now => ?_,fun y hit => ?_⟩
    · rw [registered.sites] at now
      obtain ⟨lane,kept⟩ := old n q now
      exact ⟨lane.later stay,entered slot registered kept⟩
    rcases List.mem_append.mp hit with new | hit
    · unfold adopted at work
      split at work
      · next family =>
        obtain ⟨len,each⟩ := work
        obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp new
        have low := len ▸ (List.getElem?_eq_some_iff.mp at_).choose
        have cap := low.trans_le a.arms.property
        obtain ⟨w,rfl⟩ : ∃ w : Usize, w.val = j := ⟨Usize.ofNatCore j (by
          simp [Usize.max,Usize.numBits] at cap ⊢
          omega),rfl⟩
        cases Option.some.inj (at_.symm.trans (each w _ (List.getElem?_eq_getElem low)))
        exact yard.arms family _ (List.getElem_mem low)
      next kind =>
      obtain ⟨_,⟨w',stored,rfl⟩,rfl⟩ := work
      rcases List.mem_append.mp new with front | row
      · rcases List.mem_append.mp front with head | prop
        · obtain ⟨n,mem,rfl⟩ := List.mem_map.mp head
          have housed := part.opens e.body a w' first body stored n mem
          obtain ⟨_,same,_,inside⟩ := yard.opens
          cases Option.some.inj (stored.symm.trans same)
          refine ⟨inside n mem,fun i at_ => ⟨Option.some.inj (housed.symm.trans at_),rfl⟩,
            fun x free => by rw [housed] at free; cases free⟩
        obtain ⟨m,mem,made⟩ := List.mem_filterMap.mp prop
        obtain ⟨q,read,made⟩ := Option.bind_eq_some_iff.mp made
        obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
        split at made
        · cases made
        cases Option.some.inj made
        obtain ⟨_,again,good⟩ := yard.members m mem
        cases Option.some.inj (read.symm.trans again)
        exact good
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
      obtain ⟨inside,free⟩ := written part.area first rows r mem
      obtain ⟨none_,alone⟩ := part.rows _ free
      exact ⟨inside,fun i at_ => (by rw [none_] at at_; cases at_),
        fun x _ up => (alone x up).elim⟩
    exact (rest y hit).later stay

private theorem trace {xs ts} (part : Track g B P Q home holds) (start : Tour home holds s)
    (due : ∀ y ∈ xs, Due B P home holds s y) (path : Prefix g p s xs t ts) :
    Tour home holds t ∧ ∀ y ∈ ts, Due B P home holds t y := by
  induction path with
  | refl => exact ⟨start,due⟩
  | next _ event ih => exact advance part ih.1 ih.2 event

private theorem begun {base math} (start : Initial s g p base math) : Tour home holds s := by
  intro n r read
  rw [start.sites] at read
  cases List.eq_of_mem_replicate (List.mem_of_getElem? read)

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

variable {F : Nat → Prop} {one two : graph.Instance → Prop}
  {here there side : graph.Node → Prop}
  {up : graph.Node → Option Job} {write : graph.Instance → Option graph.Member}

/-- The parts of a loaded program keep the open targets apart. -/
private theorem shared (homes : Homed g one here home) (sole : Sole g two there side up write)
    (far : Away g F) :
    Track g (fun i => one i ∧ two i) (fun n => here n ∧ (there n ∨ side n ∧ F n.val))
      (fun n => home n = none ∧ ∃ j, up n = some (.body j)) home
      (fun x n => ¬F n.val ∧ up n = some (.row x)) := by
  constructor
  · constructor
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
  · rintro i a v ⟨left,_⟩ body row n mem
    obtain ⟨b,read,stead⟩ := homes.body i left
    cases Option.some.inj (body.symm.trans read)
    obtain ⟨w,same,_,_,all⟩ := stead.opens
    cases Option.some.inj (row.symm.trans same)
    exact (all n mem).2
  · rintro n ⟨free,j,owner⟩
    exact ⟨free,fun x ⟨_,other⟩ => by cases owner.symm.trans other⟩
  rintro n e xs ⟨left,right⟩ read parts x hit
  obtain ⟨_,_,again,order,all,_⟩ := homes.node n left
  cases Option.some.inj (read.symm.trans again)
  cases Option.some.inj (parts.symm.trans order)
  refine ⟨(all x hit).2,fun y ⟨clear,holder⟩ => ?_⟩
  rcases right with real | ⟨aside,low⟩
  · obtain ⟨_,_,again,same,_,each,_⟩ := sole.node n real
    cases Option.some.inj (read.symm.trans again)
    cases Option.some.inj (parts.symm.trans same)
    by_cases fall : x.2 = .inr .Fallback
    · obtain ⟨c,p⟩ := x
      cases fall
      obtain ⟨m,k,s,y,form⟩ := position parts hit
      exact (clear (far.dots e (List.mem_of_getElem? read) m k s y c form)).elim
    exact (Job.row.inj (Option.some.inj (((each x hit).2 fall).2.symm.trans holder))).symm
  obtain ⟨_,again,shape⟩ := sole.side n aside
  cases Option.some.inj (read.symm.trans again)
  rcases shape with ⟨k,plain⟩ | ⟨o,x',y',wrap,_⟩
  · rw [plain] at parts
    cases Option.some.inj parts
    cases hit
  rw [wrap] at parts
  cases Option.some.inj parts
  cases List.mem_singleton.mp hit
  exact (clear (far.graces n.val e o x' y' low read wrap)).elim

/-- The path of an open target lies in the body that opens it. -/
theorem settled_rooted {l : Loaded} {a : Analysis} {s f k m}
    (state : Schedule.Settled l a s f k m) : Rooted a.program s := by
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  have shape := SourceScheduledResolution.shape_of_names SourceScheduledResolution.open_names
  obtain ⟨_,_,_,_,_,_,built,_⟩ := SourceSettling.settled_built state
  obtain ⟨same,entry,_⟩ : a.program = l.program ∧ a.root = l.root ∧ a.prelude = l.prelude := by
    obtain ⟨_,start⟩ := state.start
    exact SourceSettling.begin_fields start
  obtain ⟨one,here,home,homes,first⟩ :=
    SourceScheduledResolution.input_homed actions shape state.input
  obtain ⟨two,there,side,up,write,sole,second⟩ := SourceSettling.input_sole actions state.input
  obtain ⟨F,far⟩ := input_away actions state.input
  rw [← same] at homes sole far
  have part := shared homes sole far
  have root : ∀ i, a.root = some i → one i ∧ two i := fun i eq =>
    ⟨first i (entry.symm.trans eq),second i (entry.symm.trans eq)⟩
  have within := SourceLocating.settled_within state part.area root
  have lanes : Tour home (fun x n => ¬F n.val ∧ up n = some (.row x)) s := by
    obtain ⟨input,⟨old,start⟩,run⟩ := state
    obtain ⟨_,_,call,source,_⟩ := Schedule.initial_lookup actions input
    cases Result.ok_injective (call.symm.trans start)
    obtain ⟨_,_,_⟩ := SourceScheduledSettlement.opened start
    have kept := Settlement.tracks run
    obtain ⟨base,math,begin_,last,outer,initial,_,_,_,path,_,_,_,_,sites,order,_,flags⟩ :=
      source.owners
    rw [← same] at initial path
    have done : Tour home (fun x n => ¬F n.val ∧ up n = some (.row x)) last := by
      cases at_ : l.root with
      | none =>
        rw [at_] at path
        change last = begin_ at path
        rw [path]
        exact begun initial
      | some i =>
        rw [at_] at path
        obtain ⟨b,_,path⟩ := path
        refine (trace part (begun initial) (fun y hit => ?_) path).1
        cases List.mem_singleton.mp hit
        exact root i (entry.trans at_)
    intro n r read
    rw [kept.sites,sites] at read
    obtain ⟨⟨housed,lane⟩,w,at_,mem⟩ := done n r read
    refine ⟨⟨housed,fun x free up => ?_⟩,?_⟩
    · rw [kept.sites,sites]
      exact lane x free up
    have low := (List.getElem?_eq_some_iff.mp at_).choose
    have low' := flags.length_eq ▸ low
    have pair := flags.get low low'
    simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp at_).choose_spec] at pair
    have place : (a.scopes.levels.val.map Settlement.position)[r.owner.val]? =
        some (Settlement.position a.scopes.levels.val[r.owner.val]) := by
      rw [List.getElem?_map,List.getElem?_eq_getElem low']
      rfl
    rw [← kept.levels,List.getElem?_map] at place
    obtain ⟨z,now,eq⟩ := Option.map_eq_some_iff.mp place
    refine ⟨z,now,?_⟩
    have : z.occurrences = a.scopes.levels.val[r.owner.val].occurrences := by
      generalize a.scopes.levels.val[r.owner.val] = q at eq
      cases z
      cases q
      cases eq
      rfl
    rw [this,pair]
    exact mem
  have all : ∀ i t x, i ∈ s.order.val → Target a.program i t → Strict a.program t x →
      ¬F x.val ∧ ∃ r, s.sites.val[x.val]? = some (some r) ∧ r.owner = i ∧ r.in_open = true := by
    intro i t x mem ⟨b,v,body,row,hit⟩ path
    induction path with
    | here =>
      have placed := within.opens i mem b v body row t hit
      obtain ⟨r,read⟩ := (built.seen t).mp placed
      obtain ⟨left,_⟩ := within.bodies i mem
      have housed := part.opens i b v (within.bodies i mem) body row t hit
      obtain ⟨own,inside⟩ := (lanes t r read).1.1 i housed
      obtain ⟨_,same,clear⟩ := far.opens b (List.mem_of_getElem? body)
      cases Option.some.inj (row.symm.trans same)
      exact ⟨(clear t hit).2,r,read,own,inside⟩
    | @down n e q w k f _ read term ih =>
      obtain ⟨clear,r,at_,own,inside⟩ := ih
      have placed : Placed s n := (built.seen n).mpr ⟨r,at_⟩
      obtain ⟨es,parts,child⟩ : ∃ es, children a.program e.term = some es ∧
          (q,Sum.inr walk.Position.Receiver) ∈ es := by
        rw [term]
        exact ⟨_,rfl,List.mem_cons_self⟩
      have free := (far.steps e (List.mem_of_getElem? read) q w k none f term).2
      obtain ⟨z,seen⟩ := (built.seen q).mp (built.parts n e es placed read parts _ child)
      obtain ⟨left,right⟩ := within.nodes n placed
      have real : there n := right.resolve_right fun h => clear h.2
      obtain ⟨_,_,again,order,_,each,_⟩ := sole.node n real
      cases Option.some.inj (read.symm.trans again)
      cases Option.some.inj (parts.symm.trans order)
      have holder := ((each _ child).2 nofun).2
      have none_ := (part.parts n e es (within.nodes n placed) read parts _ child).1
      obtain ⟨y,now,owner,open_⟩ := (lanes q z seen).1.2 n none_ ⟨free,holder⟩
      cases Option.some.inj (Option.some.inj (at_.symm.trans now))
      exact ⟨free,z,seen,owner.symm.trans own,open_.symm.trans inside⟩
  refine ⟨fun i t x mem target path => (all i t x mem target path).2,
    fun i t x mem target path => ?_⟩
  obtain ⟨_,r,read,own,_⟩ := all i t x mem target path
  subst own
  exact (lanes x r read).2

end RustM4.Configured.SourceAnswering
