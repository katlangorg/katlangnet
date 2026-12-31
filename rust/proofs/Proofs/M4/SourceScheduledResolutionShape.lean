import Proofs.M4.SourceScheduledResolutionHomes
import Proofs.M4.DiscoverResponse

/-! Homes for the open targets of one document. Discovery requests every body
and every row once, so a target has one parent. Discovery makes no request for
the stored fallback of a dot. What the parser says about these entries is the
only other premise. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas.Std katlang_kernel Ownership SourceImage.Discovery

variable {g h : graph.Graph} {root i j : graph.Instance} {n m f : graph.Node}
  {a : graph.Algorithm} {e : graph.Expression}

/-- An entry is a fallback, or the operand of a Grace that is one. -/
def Aside (h : graph.Graph) (f n : graph.Node) : Prop :=
  n = f ∨ ∃ e left right, h.nodes.val[f.val]? = some e ∧ e.term = .Grace n left right

/-- The shape of the new part of a graph. A clause family writes no rows. The
fallback of a dot is new. It is a read, or a Grace over a read, and no body
opens it or its operand. -/
structure Plain (g h : graph.Graph) : Prop where
  family : ∀ (i : graph.Instance) a, g.bodies.val.length ≤ i.val →
    h.bodies.val[i.val]? = some a → a.kind = .Family →
      containsRows h a.opens [] ∧ containsRows h a.output []
  fallback : ∀ (n : graph.Node) e m k s x f, g.nodes.val.length ≤ n.val →
    h.nodes.val[n.val]? = some e → e.term = .Dot m k s x f → ∀ c, Aside h f c →
      g.nodes.val.length ≤ c.val ∧
      (∃ v, h.nodes.val[c.val]? = some v ∧ ((∃ key, v.term = .Read key) ∨
        c = f ∧ ∃ o left right, v.term = .Grace o left right)) ∧
      ∀ (i : graph.Instance) a v, g.bodies.val.length ≤ i.val → h.bodies.val[i.val]? = some a →
        h.rows.val[a.opens.val]? = some v → c ∉ v.val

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

/-- A needed body opens this row. -/
private def Opens (g : graph.Graph) (root : graph.Instance) (i : graph.Instance)
    (n : graph.Node) : Prop :=
  Needed g root (.body i) ∧ ∃ a v, g.bodies.val[i.val]? = some a ∧
    g.rows.val[a.opens.val]? = some v ∧ n ∈ v.val

private theorem Opens.asks (h : Opens g root i n) : Asks g root (.body i) (.row n) := by
  obtain ⟨live,a,v,body,row,mem⟩ := h
  refine ⟨_,.body body,live,rfl,List.mem_append_left _ ?_⟩
  rw [listed_row row]
  exact List.mem_map.mpr ⟨n,mem,rfl⟩

open Classical in
private noncomputable def dwelling (g : graph.Graph) (root : graph.Instance)
    (n : graph.Node) : Option graph.Instance :=
  if hit : ∃ i, Opens g root i n then some hit.choose else none

private theorem dwelling_some (one : Single g root) (h : Opens g root i n) :
    dwelling g root n = some i := by
  have hit : ∃ i, Opens g root i n := ⟨i,h⟩
  unfold dwelling
  rw [dite_eq_left hit]
  exact congrArg some (Job.body.inj (hit.choose_spec.asks.unique one h.asks))

private theorem dwelling_none (h : ∀ i, ¬Opens g root i n) : dwelling g root n = none := by
  unfold dwelling
  exact dite_eq_right fun ⟨i,hit⟩ => h i hit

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

/-- One request for each job, and the shape of the fallbacks, give the homes. -/
theorem region_homes (part : Region g h root) (inside : root.val < h.bodies.val.length)
    (plain : Plain g h) : ∃ bodies nodes home, Homed h bodies nodes home ∧ bodies root ∧
      ∀ n, nodes n → g.nodes.val.length ≤ n.val := by
  obtain ⟨links,safe,one,fresh⟩ := part
  let near : graph.Node → Prop := fun c => ∃ (d : graph.Node) (e : graph.Expression) (m : graph.Node)
      (k : graph.Name) (s : Option graph.Site) (x : Option graph.Rows) (f : graph.Node),
    Needed h root (.row d) ∧ h.nodes.val[d.val]? = some e ∧ e.term = .Dot m k s x f ∧ Aside h f c
  have closed : ∀ c, near c → dwelling h root c = none := by
    rintro c ⟨d,e,m,k,s,x,f,live,read,dot,side⟩
    refine dwelling_none ?_
    rintro i ⟨need,a,v,body,row,mem⟩
    exact ((plain.fallback d e m k s x f (fresh _ live) read dot c side).2.2 i a v
      (fresh _ need) body row) mem
  have free : ∀ {p c}, Asks h root p (.row c) → (∀ i, p ≠ .body i) → dwelling h root c = none :=
    fun {p c} edge away => dwelling_none fun i hit => away i (edge.unique one hit.asks)
  refine ⟨fun i => Needed h root (.body i),fun n => Needed h root (.row n) ∨ near n,
    dwelling h root,⟨?_,?_⟩,.start,?_⟩
  · intro i live
    obtain ⟨a,body⟩ := Absent.element ((stored links inside live).1 i rfl)
    have mem := List.mem_of_getElem? body
    obtain ⟨v,opens⟩ := Absent.element (safe.opens a mem)
    obtain ⟨w,output⟩ := Absent.element (safe.outputs a mem)
    have ask : ∀ c ∈ contents h a, Asks h root (.body i) c := fun c hit =>
      ⟨_,.body body,live,rfl,hit⟩
    have split := once one (.body body) live
    change (contents h a).Nodup at split
    refine ⟨a,body,⟨⟨v,opens,?_,?_,?_⟩,⟨w,output,?_⟩,?_,?_⟩⟩
    · have first := (List.nodup_append.mp split).1
      rw [listed_row opens] at first
      exact first.of_map _
    · intro kind
      obtain ⟨⟨u,read,blank⟩,_⟩ := plain.family i a (fresh _ live) body kind
      cases Option.some.inj (opens.symm.trans read)
      exact blank
    · intro n hit
      have here : Opens h root i n := ⟨live,a,v,body,opens,hit⟩
      exact ⟨.inl here.asks.needed,dwelling_some one here⟩
    · intro n hit
      by_cases kind : a.kind = .Family
      · obtain ⟨_,⟨u,read,blank⟩⟩ := plain.family i a (fresh _ live) body kind
        cases Option.some.inj (output.symm.trans read)
        rw [blank] at hit
        cases hit
      have seen : Job.row n ∈ a.properties.val.map (propJob h) ++ rowJobs h a.output := by
        refine List.mem_append_right _ ?_
        rw [listed_row output]
        exact List.mem_map.mpr ⟨n,hit,rfl⟩
      rw [ordinary h kind] at ask split
      have edge := ask _ (List.mem_append_right _ seen)
      refine ⟨.inl edge.needed,dwelling_none fun k open_ => ?_⟩
      cases Job.body.inj (edge.unique one open_.asks)
      obtain ⟨_,b,u,again,row,mem⟩ := open_
      cases Option.some.inj (body.symm.trans again)
      refine (List.nodup_append.mp split).2.2 (Job.row n) ?_ _ seen rfl
      rw [listed_row row]
      exact List.mem_map.mpr ⟨n,mem,rfl⟩
    · intro kind x hit
      refine (ask (.body x.body) ?_).needed
      simp only [contents,kind]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x,hit,rfl⟩)
    · intro kind m hit
      obtain ⟨p,read⟩ := Absent.element (safe.properties a mem m hit)
      have edge := ask (propJob h m) (by
        rw [ordinary h kind]
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,hit,rfl⟩)))
      refine ⟨p,read,?_⟩
      simpa only [propJob,read] using edge.needed
  · rintro n (live | ⟨d,e,m,k,s,x,f,live,read,dot,side⟩)
    · obtain ⟨e,read⟩ := Absent.element ((stored links inside live).2 n rfl)
      obtain ⟨xs,order,_⟩ := safe.terms e (List.mem_of_getElem? read)
      have head : (expression n xs e.term).head = .row n := by cases e.term <;> rfl
      have src : Written h (expression n xs e.term) := .row read order
      refine ⟨e,xs,read,order,fun y hit => ?_,fun i form => ?_⟩
      · by_cases side : y.2 = .inr .Fallback
        · obtain ⟨c,p⟩ := y
          cases side
          obtain ⟨m,k,s,x,dot⟩ := position order hit
          have here : near c := ⟨n,e,m,k,s,x,c,live,read,dot,.inl rfl⟩
          exact ⟨.inr here,closed c here⟩
        have edge : Asks h root (.row n) (.row y.1) := by
          refine ⟨_,src,by rw [head]; exact live,head,?_⟩
          have below : (expression n xs e.term).below =
              xs.flatMap SourceImage.Discovery.target := by
            cases eq : e.term
            case Block b =>
              rw [eq] at order
              cases Option.some.inj order
              cases hit
            all_goals rfl
          rw [below]
          refine List.mem_flatMap.mpr ⟨y,hit,?_⟩
          obtain ⟨c,p⟩ := y
          unfold SourceImage.Discovery.target
          split
          · next eq => cases eq; exact (side rfl).elim
          · next eq => cases eq; exact List.mem_singleton_self _
        exact ⟨.inl edge.needed,free edge fun _ => nofun⟩
      refine .next src (by rw [head]; exact live) ?_
      rw [form]
      exact List.mem_singleton_self _
    obtain ⟨_,⟨v,at_,shape⟩,_⟩ := plain.fallback d e m k s x f (fresh _ live) read dot n side
    rcases shape with ⟨key,bare⟩ | ⟨rfl,o,left,right,wrap⟩
    · exact ⟨v,[],at_,by rw [bare]; rfl,by simp,fun i form => by rw [bare] at form; cases form⟩
    have here : near o := ⟨d,e,m,k,s,x,n,live,read,dot,.inr ⟨v,left,right,at_,wrap⟩⟩
    refine ⟨v,_,at_,by rw [wrap]; rfl,fun y hit => ?_,fun i form => by rw [wrap] at form; cases form⟩
    simp only [tagged,List.mem_singleton] at hit
    subst hit
    exact ⟨.inr here,closed o here⟩
  rintro n (live | ⟨d,e,m,k,s,x,f,live,read,dot,side⟩)
  · exact fresh _ live
  exact (plain.fallback d e m k s x f (fresh _ live) read dot n side).1

end RustM4.Configured.SourceScheduledResolution
