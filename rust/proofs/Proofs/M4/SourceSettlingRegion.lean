import Proofs.M4.SourceSettlingMembers
import Proofs.M4.SourceScheduledResolutionAsideReached

/-! One holder for each expression of a document. Discovery requests every
body and every expression once, so an output and an operand belong to one body
or to one expression. The stored name of a dot stands beside them. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel Ownership SourceImage.Discovery
open SourceScheduledResolution (Plain Aside)

/-- One body of a part of the program. Its rows belong to it alone, and a body
on the right side of a deconstruction has one declaration. -/
structure Rooted (g : graph.Graph) (bodies : graph.Instance → Prop) (nodes : graph.Node → Prop)
    (up : graph.Node → Option Job) (write : graph.Instance → Option graph.Member)
    (i : graph.Instance) (a : graph.Algorithm) : Prop where
  opens : ∃ v, g.rows.val[a.opens.val]? = some v ∧ ∀ n ∈ v.val, nodes n
  output : ∃ v, g.rows.val[a.output.val]? = some v ∧ v.val.Nodup ∧
    ∀ n ∈ v.val, nodes n ∧ up n = some (.body i)
  family : a.kind = .Family → a.properties.val = []
  arms : a.kind = .Family → ∀ x ∈ a.arms.val, bodies x.body
  members : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p ∧ bodies p.body ∧
    (Access.Placement.Holder g p.body.val → write p.body = some m)

/-- A part of the program in which each expression has one holder. -/
structure Sole (g : graph.Graph) (bodies : graph.Instance → Prop)
    (nodes side : graph.Node → Prop) (up : graph.Node → Option Job)
    (write : graph.Instance → Option graph.Member) : Prop where
  body : ∀ i, bodies i → ∃ a, g.bodies.val[i.val]? = some a ∧ Rooted g bodies nodes up write i a
  node : ∀ n, nodes n → ∃ e xs, g.nodes.val[n.val]? = some e ∧ children g e.term = some xs ∧
    (xs.flatMap target).Nodup ∧
    (∀ x ∈ xs, (x.2 = .inr .Fallback → side x.1) ∧
      (x.2 ≠ .inr .Fallback → nodes x.1 ∧ up x.1 = some (.row n))) ∧
    ∀ i, e.term = .Block i → bodies i
  side : ∀ n, side n → ∃ e, g.nodes.val[n.val]? = some e ∧ ((∃ k, e.term = .Read k) ∨
    ∃ o left right, e.term = .Grace o left right ∧ side o)

variable {g h : graph.Graph} {root i j : graph.Instance} {n m f : graph.Node}
  {a : graph.Algorithm} {e : graph.Expression}

/-- A request of a needed record. -/
private def Asks (g : graph.Graph) (root : graph.Instance) (parent child : Job) : Prop :=
  ∃ r, Written g r ∧ Needed g root r.head ∧ r.head = parent ∧ child ∈ r.below

variable {parent other child : Job}

private theorem Asks.needed (edge : Asks g root parent child) : Needed g root child := by
  obtain ⟨_,src,live,_,hit⟩ := edge
  exact .next src live hit

private theorem once {r : Record} (one : Single g root) (src : Written g r)
    (live : Needed g root r.head) : r.below.Nodup := by
  have check := one [r] (List.singleton_sublist.mpr (listed src)) (by simp [live])
  change (Job.body root :: [r].flatMap Record.below).Nodup at check
  simpa using (List.nodup_cons.mp check).2

private theorem Asks.unique (left : Asks g root parent child) (one : Single g root)
    (right : Asks g root other child) : parent = other := by
  obtain ⟨r,src,live,rfl,x⟩ := left
  obtain ⟨q,dst,active,rfl,y⟩ := right
  by_contra ne
  have pair : [r,q].Nodup := by simp [show r ≠ q from fun h => ne (congrArg Record.head h)]
  have found : [r,q] ⊆ table g := by
    intro z hit
    simp at hit
    rcases hit with rfl | rfl
    · exact listed src
    exact listed dst
  obtain ⟨rs,perm,part⟩ := pair.subperm found
  have needed : ∀ z ∈ rs, Needed g root z.head := by
    intro z hit
    have mem : z ∈ [r,q] := perm.subset hit
    simp at mem
    rcases mem with rfl | rfl
    · exact live
    exact active
  have unique : ([r,q].flatMap Record.below).Nodup :=
    (perm.flatMap_right Record.below).nodup_iff.mp (List.nodup_cons.mp (one rs part needed)).2
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at unique
  exact (List.nodup_append.mp unique).2.2 _ x _ y rfl

private theorem ordinary (g : graph.Graph) (kind : a.kind ≠ .Family) :
    contents g a = rowJobs g a.opens ++
      (a.properties.val.map (propJob g) ++ rowJobs g a.output) := by
  unfold contents
  split <;> first | contradiction | rfl

private theorem listed_row {r : graph.Rows} {v} (read : g.rows.val[r.val]? = some v) :
    rowJobs g r = v.val.map Job.row := by simp [rowJobs,read]

/-- Every requested address is stored. -/
private theorem stored (links : Edges g) (inside : root.val < g.bodies.val.length) {j : Job}
    (live : Needed g root j) : (∀ i, j = .body i → i.val < g.bodies.val.length) ∧
      ∀ n, j = .row n → n.val < g.nodes.val.length := by
  cases live with
  | start => exact ⟨fun i eq => by cases eq; exact inside,fun _ => nofun⟩
  | @next r c src _ hit =>
    have rowsAt (id : graph.Rows) (low : id.val < g.rows.val.length) : ∀ x ∈ rowJobs g id,
        (∀ i, x = .body i → i.val < g.bodies.val.length) ∧
          ∀ n, x = .row n → n.val < g.nodes.val.length := by
      obtain ⟨_,get⟩ := Absent.element low
      rw [listed_row get]
      intro x mem
      obtain ⟨n,seen,rfl⟩ := List.mem_map.mp mem
      refine ⟨fun _ => nofun,fun m eq => ?_⟩
      cases eq
      exact links.rows _ (List.mem_of_getElem? get) _ seen
    cases src with
    | @body b a get =>
      have mem := List.mem_of_getElem? get
      obtain ⟨opens,output,_,_,_,arms⟩ := links.entries a mem
      rcases List.mem_append.mp hit with first | later
      · exact rowsAt _ opens _ first
      split at later
      · obtain ⟨u,seen,rfl⟩ := List.mem_map.mp later
        exact ⟨fun i eq => by cases eq; exact (arms _ seen).1,fun _ => nofun⟩
      rcases List.mem_append.mp later with property | last
      · obtain ⟨m,seen,rfl⟩ := List.mem_map.mp property
        obtain ⟨p,at_⟩ := Absent.element (links.properties _ mem m seen)
        simp only [propJob,at_]
        exact ⟨fun i eq => by cases eq; exact links.members _ (List.mem_of_getElem? at_),
          fun _ => nofun⟩
      exact rowsAt _ output _ last
    | @row n e es get order =>
      by_cases block : ∃ b, e.term = .Block b
      · obtain ⟨b,eq⟩ := block
        obtain ⟨_,_,valid⟩ := node_links links get
        rw [eq] at valid hit
        cases List.mem_singleton.mp hit
        refine ⟨fun i eq => ?_,fun _ => nofun⟩
        cases eq
        exact valid.inside (Structural.bare (.Body b)) List.mem_cons_self
      have project : (expression n es e.term).below =
          es.flatMap SourceImage.Discovery.target := by
        cases eq : e.term
        case Block b => exact (block ⟨b,eq⟩).elim
        all_goals rfl
      rw [project] at hit
      obtain ⟨addr,seen,item⟩ := List.mem_flatMap.mp hit
      have low := child_address links get order seen
      unfold SourceImage.Discovery.target at item
      split at item
      · contradiction
      cases List.mem_singleton.mp item
      exact ⟨fun _ => nofun,fun n eq => by cases eq; exact low⟩

open Classical in
private noncomputable def above (g : graph.Graph) (root : graph.Instance)
    (n : graph.Node) : Option Job :=
  if hit : ∃ p, Asks g root p (.row n) then some hit.choose else none

private theorem above_some (one : Single g root) (h : Asks g root parent (.row n)) :
    above g root n = some parent := by
  have hit : ∃ p, Asks g root p (.row n) := ⟨_,h⟩
  unfold above
  rw [dite_eq_left hit]
  exact congrArg some (hit.choose_spec.unique one h)

/-- A needed body declares this member, and the member has this body. -/
private def Gives (g : graph.Graph) (root j : graph.Instance) (m : graph.Member) : Prop :=
  ∃ i a, Needed g root (.body i) ∧ g.bodies.val[i.val]? = some a ∧ a.kind ≠ .Family ∧
    m ∈ a.properties.val ∧ propJob g m = .body j

private theorem Gives.asks {m : graph.Member} (h : Gives g root j m) :
    ∃ i a, Needed g root (.body i) ∧ g.bodies.val[i.val]? = some a ∧ a.kind ≠ .Family ∧
      m ∈ a.properties.val ∧ propJob g m = .body j ∧ Asks g root (.body i) (.body j) := by
  obtain ⟨i,a,live,read,kind,mem,eq⟩ := h
  refine ⟨i,a,live,read,kind,mem,eq,_,.body read,live,rfl,?_⟩
  change Job.body j ∈ contents g a
  rw [ordinary g kind,← eq]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,mem,rfl⟩))

private theorem Gives.unique {m k : graph.Member} (one : Single g root)
    (left : Gives g root j m) (right : Gives g root j k) : m = k := by
  obtain ⟨i,a,live,read,kind,mem,eq,ask⟩ := left.asks
  obtain ⟨i',a',_,read',_,mem',eq',ask'⟩ := right.asks
  cases Job.body.inj (ask.unique one ask')
  cases Option.some.inj (read.symm.trans read')
  have split := once one (.body read) live
  change (contents g a).Nodup at split
  rw [ordinary g kind] at split
  have own := (List.nodup_append.mp (List.nodup_append.mp split).2.1).1
  exact List.inj_on_of_nodup_map own mem mem' (eq.trans eq'.symm)

open Classical in
private noncomputable def giver (g : graph.Graph) (root j : graph.Instance) : Option graph.Member :=
  if hit : ∃ m, Gives g root j m then some hit.choose else none

private theorem giver_some {m : graph.Member} (one : Single g root) (h : Gives g root j m) :
    giver g root j = some m := by
  have hit : ∃ m, Gives g root j m := ⟨m,h⟩
  unfold giver
  rw [dite_eq_left hit]
  exact congrArg some (hit.choose_spec.unique one h)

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

/-- One request for each job gives one holder for each expression. -/
theorem region_sole (part : Region g h root) (inside : root.val < h.bodies.val.length)
    (plain : Plain g h)
    (lone : ∀ (i : graph.Instance) a, g.bodies.val.length ≤ i.val →
      h.bodies.val[i.val]? = some a → a.kind = .Family → a.properties.val = []) :
    ∃ bodies nodes side up write, Sole h bodies nodes side up write ∧ bodies root ∧
      (∀ i, bodies i → g.bodies.val.length ≤ i.val) ∧
      (∀ n, nodes n → g.nodes.val.length ≤ n.val) := by
  obtain ⟨links,safe,one,fresh⟩ := part
  let near : graph.Node → Prop := fun c => ∃ (d : graph.Node) (e : graph.Expression) (m :
      graph.Node)
      (k : graph.Name) (s : Option graph.Site) (x : Option graph.Rows) (f : graph.Node),
    Needed h root (.row d) ∧ h.nodes.val[d.val]? = some e ∧ e.term = .Dot m k s x f ∧ Aside h f c
  refine ⟨fun i => Needed h root (.body i),fun n => Needed h root (.row n),near,
    above h root,giver h root,⟨?_,?_,?_⟩,.start,fun i live => fresh _ live,
    fun n live => fresh _ live⟩
  · intro i live
    obtain ⟨a,body⟩ := Absent.element ((stored links inside live).1 i rfl)
    have mem := List.mem_of_getElem? body
    obtain ⟨v,opens⟩ := Absent.element (safe.opens a mem)
    obtain ⟨w,output⟩ := Absent.element (safe.outputs a mem)
    have ask : ∀ c ∈ contents h a, Asks h root (.body i) c := fun c hit =>
      ⟨_,.body body,live,rfl,hit⟩
    have split := once one (.body body) live
    change (contents h a).Nodup at split
    have rowsOf : w.val.Nodup ∧ ∀ n ∈ w.val, Job.row n ∈ contents h a := by
      by_cases kind : a.kind = .Family
      · obtain ⟨_,⟨u,read,blank⟩⟩ := plain.family i a (fresh _ live) body kind
        cases Option.some.inj (output.symm.trans read)
        rw [blank]
        exact ⟨.nil,by simp⟩
      rw [ordinary h kind] at split ⊢
      have last := (List.nodup_append.mp (List.nodup_append.mp split).2.1).2.1
      rw [listed_row output] at last ⊢
      exact ⟨last.of_map _,fun n hit => List.mem_append_right _
        (List.mem_append_right _ (List.mem_map.mpr ⟨n,hit,rfl⟩))⟩
    refine ⟨a,body,⟨v,opens,fun n hit => ?_⟩,⟨w,output,rowsOf.1,fun n hit => ?_⟩,
      lone i a (fresh _ live) body,fun kind x hit => ?_,fun m hit => ?_⟩
    · refine (ask (.row n) (List.mem_append_left _ ?_)).needed
      rw [listed_row opens]
      exact List.mem_map.mpr ⟨n,hit,rfl⟩
    · have edge := ask _ (rowsOf.2 n hit)
      exact ⟨edge.needed,above_some one edge⟩
    · refine (ask (.body x.body) ?_).needed
      simp only [contents,kind]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x,hit,rfl⟩)
    have kind : a.kind ≠ .Family := fun kind => by
      rw [lone i a (fresh _ live) body kind] at hit
      cases hit
    obtain ⟨p,read⟩ := Absent.element (safe.properties a mem m hit)
    have named : propJob h m = .body p.body := by simp only [propJob,read]
    have edge := ask (propJob h m) (by
      rw [ordinary h kind]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,hit,rfl⟩)))
    rw [named] at edge
    exact ⟨p,read,edge.needed,fun _ => giver_some one ⟨i,a,live,body,kind,hit,named⟩⟩
  · intro n live
    obtain ⟨e,read⟩ := Absent.element ((stored links inside live).2 n rfl)
    obtain ⟨xs,order,_⟩ := safe.terms e (List.mem_of_getElem? read)
    have head : (expression n xs e.term).head = .row n := by cases e.term <;> rfl
    have src : Written h (expression n xs e.term) := .row read order
    have single := once one src (by rw [head]; exact live)
    by_cases block : ∃ b, e.term = .Block b
    · obtain ⟨b,form⟩ := block
      rw [form] at order
      cases Option.some.inj order
      refine ⟨e,[],read,by rw [form]; rfl,.nil,by simp,fun i form => ?_⟩
      refine .next src (by rw [head]; exact live) ?_
      rw [form]
      exact List.mem_singleton_self _
    have below : (expression n xs e.term).below = xs.flatMap SourceImage.Discovery.target := by
      cases eq : e.term
      case Block b => exact (block ⟨b,eq⟩).elim
      all_goals rfl
    rw [below] at single
    refine ⟨e,xs,read,order,single,fun y hit => ⟨fun side => ?_,fun side => ?_⟩,
      fun i form => (block ⟨i,form⟩).elim⟩
    · obtain ⟨c,p⟩ := y
      cases side
      obtain ⟨m,k,s,x,dot⟩ := position order hit
      exact ⟨n,e,m,k,s,x,c,live,read,dot,.inl rfl⟩
    have edge : Asks h root (.row n) (.row y.1) := by
      refine ⟨_,src,by rw [head]; exact live,head,?_⟩
      rw [below]
      refine List.mem_flatMap.mpr ⟨y,hit,?_⟩
      obtain ⟨c,p⟩ := y
      unfold SourceImage.Discovery.target
      split
      · next eq => cases eq; exact (side rfl).elim
      · next eq => cases eq; exact List.mem_singleton_self _
    exact ⟨edge.needed,above_some one edge⟩
  rintro n ⟨d,e,m,k,s,x,f,live,read,dot,side⟩
  obtain ⟨_,⟨v,at_,shape⟩,_⟩ := plain.fallback d e m k s x f (fresh _ live) read dot n side
  rcases shape with ⟨key,bare⟩ | ⟨rfl,o,left,right,wrap⟩
  · exact ⟨v,at_,.inl ⟨key,bare⟩⟩
  exact ⟨v,at_,.inr ⟨o,left,right,wrap,d,e,m,k,s,x,n,live,read,dot,.inr ⟨v,left,right,at_,wrap⟩⟩⟩

end RustM4.Configured.SourceSettling
