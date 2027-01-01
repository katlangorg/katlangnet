import Proofs.M4.SourceSheetAnswersLower
import Proofs.M4.SourceSettlingWalk

/-! The visited call sites exhaust the physical targets. A call has one
callee and one slot per argument. The unique parent of each expression
separates all those targets, even under spread, from the clause body. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open SourceImage.Discovery (Job target)
open Configured.SourceSettling (Built Placed Sole)

variable {o : Opening} {d : Cast} {i n k : Usize}

private theorem back {a : Settled o} (hit : Placed a.u n) : Placed o.s.scopes n := by
  obtain ⟨l,mem,here⟩ := hit
  have mapped := List.mem_map_of_mem (f := Settlement.position) mem
  rw [(Settlement.tracks a.settle).levels] at mapped
  obtain ⟨v,seen,eq⟩ := List.mem_map.mp mapped
  have same := congrArg scope.Level.occurrences eq
  change v.occurrences = l.occurrences at same
  exact ⟨v,seen,by rwa [same]⟩

private theorem placedRow {a : Settled o} {bodies l}
    (built : Built o.l.program bodies a.u) (hit : i ∈ o.s.scopes.order.val)
    (get : o.s.scopes.levels.val[i.val]? = some l) :
    Placed a.u (if i = 0#usize then o.row else (o.c.map Cast.item).getD o.row) := by
  have mapped := List.mem_map_of_mem (f := Settlement.position) (List.mem_of_getElem? get)
  rw [← (Settlement.tracks a.settle).levels] at mapped
  obtain ⟨v,seen,eq⟩ := List.mem_map.mp mapped
  have same := congrArg scope.Level.written eq
  change v.written = l.written at same
  have listed := rows hit get
  rw [←same] at listed
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp (listed.symm ▸ List.mem_cons_self)
  rw [←eq]
  exact built.rows v seen _ mem

private structure Tree (o : Opening) (d : Cast) where
  nodes : graph.Node → Prop
  up : graph.Node → Option Job
  root : nodes o.row
  first : up o.row = some (.body 0#usize)
  item : up d.item = some (.body d.prop.body)
  step : ∀ (n : graph.Node) e es, nodes n → o.l.program.nodes.val[n.val]? = some e →
    children o.l.program e.term = some es →
    (es.flatMap target).Nodup ∧ ∀ x ∈ es, x.2 ≠ .inr .Fallback →
      nodes x.1 ∧ up x.1 = some (.row n)

private theorem tree (a : Settled o) (h : o.c = some d) :
    ∃ tr : Tree o d, Placed o.s.scopes d.item ∧
      ∀ n, tr.nodes n → Placed o.s.scopes n := by
  have state : Configured.Schedule.Settled o.l o.s a.u a.f a.layers a.a :=
    ⟨o.input,⟨none,o.start.run⟩,a.settle⟩
  obtain ⟨_,_,_,_,_,_,built,_⟩ := Configured.SourceSettling.settled_built state
  rw [o.start.fields.table] at built
  obtain ⟨_,nodes,_,up,_,part,rooted⟩ := Configured.SourceSettling.input_sole
    SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions o.input
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨_,get,main⟩ := part.body _ (rooted _ load.root)
  cases Option.some.inj (get.symm.trans (way o).body)
  obtain ⟨_,out,_,outputs⟩ := main.output
  obtain ⟨_,row,one⟩ := (way o).output
  cases Option.some.inj (row.symm.trans out)
  obtain ⟨live,first⟩ := outputs o.row (by simp [one])
  obtain ⟨_,data⟩ := clause h
  obtain ⟨_,prop,active,_⟩ := main.members d.member (by simp [(way o).members,h])
  cases Option.some.inj (data.member.symm.trans prop)
  obtain ⟨_,body,proc⟩ := part.body _ active
  cases Option.some.inj (data.body.symm.trans body)
  obtain ⟨_,out',_,outputs'⟩ := proc.output
  obtain ⟨_,row',one'⟩ := data.proc.output
  cases Option.some.inj (row'.symm.trans out')
  obtain ⟨_,item⟩ := outputs' d.item (by simp [one'])
  obtain ⟨_,atRoot,_⟩ := o.order.1.root
  obtain ⟨_,atBody,_⟩ := o.order.1.inner d h
  have placed : Placed a.u o.row := by
    simpa using placedRow (a := a) built (by simp [o.order.1.order]) atRoot
  have inside : Placed a.u d.item := by
    simpa [data.apart,h] using placedRow (a := a) built (by simp [o.order.1.order,h]) atBody
  refine ⟨⟨fun n => nodes n ∧ Placed a.u n,up,⟨live,placed⟩,first,item,?_⟩,
    back (a := a) inside,fun _ hn => back (a := a) hn.2⟩
  rintro n e es ⟨node,seen⟩ hit child
  obtain ⟨_,_,get,parts,once,next,_⟩ := part.node _ node
  cases Option.some.inj (get.symm.trans hit)
  cases Option.some.inj (parts.symm.trans child)
  refine ⟨once,fun x mem pos => ?_⟩
  obtain ⟨has,parent⟩ := (next x mem).2 pos
  exact ⟨⟨has,built.parts _ _ _ seen hit child x mem⟩,parent⟩

private theorem argumentJobs (xs : List graph.Node) :
    (arguments xs).flatMap target = xs.map Job.row := by
  unfold arguments
  generalize 0 = i
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.map_cons,List.flatMap_cons,ih]
    rfl

variable {tr : Tree o d} {x : graph.Expression} {r : graph.Rows} {xs : List graph.Node}

private theorem Tree.call (tr : Tree o d) (live : tr.nodes i)
    (get : o.l.program.nodes.val[i.val]? = some x) (form : x.term = .Call n r)
    (args : Bundle o.l.program r xs) :
    (tr.nodes n ∧ tr.up n = some (.row i)) ∧ xs.Nodup ∧
      ∀ a ∈ xs, tr.nodes a ∧ tr.up a = some (.row i) := by
  obtain ⟨v,read,eq⟩ := args
  have edges : children o.l.program x.term = some (tagged .Callee n :: arguments xs) := by
    simp [form,children,read,eq]
  obtain ⟨single,next⟩ := tr.step i x _ live get edges
  rw [List.flatMap_cons,argumentJobs] at single
  refine ⟨next _ List.mem_cons_self (by simp [tagged]),?_,?_⟩
  · exact (List.Nodup.of_map Job.row) (List.nodup_append.mp single).2.1
  intro a hit
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp hit
  have mem : (a,Sum.inl j) ∈ arguments xs :=
    List.mem_map.mpr ⟨(a,j),List.mem_zipIdx_iff_getElem?.mpr at_,rfl⟩
  exact next _ (List.mem_cons_of_mem _ mem) (by simp)

-- A direct call beneath one argument is either at that slot or at its
-- expanded child. The parent of the call determines which slot it uses.
private def SlotOf (tr : Tree o d) (a i : graph.Node) :=
  tr.up a = some (.row o.row) ∧ (i = a ∨ tr.up i = some (.row a))

private theorem SlotOf.apart {a : graph.Node} (h : SlotOf tr a i) : i ≠ o.row := by
  rintro rfl
  rcases h with ⟨u,rfl|v⟩
  · cases tr.first.symm.trans u
  cases tr.first.symm.trans v

private theorem SlotOf.unique {a b : graph.Node} (h : SlotOf tr a i) (j : SlotOf tr b i) : a = b := by
  rcases h with ⟨u,rfl|h⟩ <;> rcases j with ⟨v,rfl|j⟩
  · rfl
  · cases Option.some.inj (u.symm.trans j)
    cases tr.first.symm.trans v
  · cases Option.some.inj (h.symm.trans v)
    cases tr.first.symm.trans u
  exact Job.row.inj (Option.some.inj (h.symm.trans j))

private def Callee (tr : Tree o d) (n i : graph.Node) :=
  tr.nodes n ∧ tr.up n = some (.row i) ∧
    ∃ x ∈ o.l.program.nodes.val, ∃ r, x.term = .Call n r ∧ Reads o.l.program n d.prop.name

private def Beneath (tr : Tree o d) (a n : graph.Node) := ∃ i, SlotOf tr a i ∧ Callee tr n i

private theorem inner {a : graph.Node} {e : syntax.Expression}
    (term : Inner o.l.program d.prop.name i e) (live : tr.nodes i) (under : SlotOf tr a i) :
    ∃ ns, List.Nodup ns ∧ ns.length = ParserCalls.leafCalls e ∧ ∀ n ∈ ns, Beneath tr a n := by
  cases term with
  | constant => exact ⟨[],by simp,rfl,by simp⟩
  | @nested _ f _ _ _ get call _ read empty =>
    obtain ⟨⟨node,parent⟩,_⟩ := tr.call live get call empty
    refine ⟨[f],by simp,rfl,?_⟩
    intro n hit
    cases List.mem_singleton.mp hit
    exact ⟨_,under,node,parent,_,List.mem_of_getElem? get,_,call,read⟩

private theorem argument {a : graph.Node} {w : syntax.Argument}
    (term : Slot o.l.program d.prop.name a w)
    (live : tr.nodes a ∧ tr.up a = some (.row o.row)) :
    ∃ ns, List.Nodup ns ∧ ns.length = ParserCalls.leafCalls w.expression ∧
      ∀ n ∈ ns, Beneath tr a n := by
  cases term with
  | plain term => exact inner term live.1 ⟨live.2,.inl rfl⟩
  | @spread _ c _ _ get form term =>
    have child := tr.step a _ [tagged .Expanded c] live.1 get (by rw [form]; rfl)
    obtain ⟨node,parent⟩ := child.2 _ List.mem_cons_self (by simp [tagged])
    exact inner term node ⟨live.2,.inr parent⟩

private theorem slots {ws}
    (pairs : List.Forall₂ (Slot o.l.program d.prop.name) xs ws) (once : xs.Nodup)
    (live : ∀ a ∈ xs, tr.nodes a ∧ tr.up a = some (.row o.row)) :
    ∃ ns, List.Nodup ns ∧ ns.length = ParserCalls.innerCalls ws ∧
      ∀ n ∈ ns, ∃ a ∈ xs, Beneath tr a n := by
  induction pairs with
  | nil => exact ⟨[],by simp,rfl,by simp⟩
  | @cons a w tail ws pair _ ih =>
    obtain ⟨xs,one,length,first⟩ := argument pair (live _ List.mem_cons_self)
    obtain ⟨ys,two,size,rest⟩ := ih once.tail (fun b mem => live b (List.mem_cons_of_mem _ mem))
    refine ⟨xs ++ ys,List.nodup_append.mpr ⟨one,two,?_⟩,?_,?_⟩
    · intro n here m there eq
      subst m
      obtain ⟨i,u,_,p,_⟩ := first n here
      obtain ⟨b,hit,j,v,_,q,_⟩ := rest n there
      cases Option.some.inj (p.symm.trans q)
      exact (List.nodup_cons.mp once).1 ((u.unique v).symm ▸ hit)
    · simp [length,size,ParserCalls.innerCalls]
    intro n hit
    rcases List.mem_append.mp hit with left|right
    · exact ⟨a,List.mem_cons_self,first n left⟩
    obtain ⟨b,at_,info⟩ := rest n right
    exact ⟨b,List.mem_cons_of_mem _ at_,info⟩

private theorem listed (tr : Tree o d) (h : o.c = some d) :
    ∃ ns, List.Nodup ns ∧ ns.length = ParserCalls.calls o.p.worksheet ∧
      ∀ n ∈ ns, ∃ i, Callee tr n i := by
  have shape := scene o
  rw [h] at shape
  generalize o.p.worksheet = w at shape ⊢
  cases shape with
  | call _ _ data =>
    obtain ⟨_,get,form,_⟩ := data.call.row
    obtain ⟨⟨node,parent⟩,once,live⟩ := tr.call tr.root get form data.call.args
    obtain ⟨ns,one,size,inside⟩ := slots data.call.each once live
    refine ⟨d.callee :: ns,List.nodup_cons.mpr ⟨?_,one⟩,by simp [size,ParserCalls.calls],?_⟩
    · intro hit
      obtain ⟨_,_,i,place,_,at_,_⟩ := inside d.callee hit
      exact place.apart (Job.row.inj (Option.some.inj (at_.symm.trans parent)))
    intro n hit
    rcases List.mem_cons.mp hit with rfl|hit
    · exact ⟨_,node,parent,_,List.mem_of_getElem? get,_,form,data.call.callee⟩
    obtain ⟨_,_,i,_,callee⟩ := inside n hit
    exact ⟨i,callee⟩

-- Another target would make a list of distinct handles longer than
-- the parser's bound, contained in the list supplied by that bound.
private theorem covers (tr : Tree o d) (h : o.c = some d)
    (call : ∃ x ∈ o.l.program.nodes.val, ∃ r, x.term = .Call n r)
    (read : Reads o.l.program n k) : tr.nodes n ∧ n ≠ d.item := by
  obtain ⟨ys,bound,all⟩ := callBound o
  obtain ⟨xs,one,size,every⟩ := listed tr h
  have subset : xs ⊆ ys := by
    intro m hit
    obtain ⟨_,_,_,x,mem,r,eq,has⟩ := every _ hit
    exact all x mem m r _ eq has
  have hit : n ∈ xs := by
    by_contra miss
    obtain ⟨x,mem,r,eq⟩ := call
    have sub : (n :: xs) ⊆ ys := List.cons_subset.mpr ⟨all x mem _ _ _ eq read,subset⟩
    have lt := (List.nodup_cons.mpr ⟨miss,one⟩).length_le_of_subset sub
    rw [List.length_cons] at lt
    omega
  obtain ⟨i,node,at_,_⟩ := every n hit
  refine ⟨node,fun eq => ?_⟩
  rw [eq,tr.item] at at_
  cases at_

def AtLevel (o : Opening) (i : graph.Instance) (n : graph.Node) :=
  ∃ l, o.s.scopes.levels.val[i.val]? = some l ∧ n ∈ l.occurrences.val

private theorem located (hit : Placed o.s.scopes n) : ∃ i, AtLevel o i n := by
  obtain ⟨l,mem,here⟩ := hit
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨i,pos⟩ := Lowering.address
    ((List.getElem?_eq_some_iff.mp get).1.trans_le o.s.scopes.levels.property)
  exact ⟨i,l,by rwa [pos],here⟩

/-- Every physical call of the declared name reads at the root. -/
theorem callAt (a : Settled o) (h : o.c = some d) {x r}
    (get : o.l.program.nodes.val[i.val]? = some x) (form : x.term = .Call n r)
    (read : Reads o.l.program n d.prop.name) : AtLevel o 0#usize n := by
  obtain ⟨tr,_,seen⟩ := tree a h
  obtain ⟨node,ne⟩ := covers tr h ⟨_,List.mem_of_getElem? get,_,form⟩ read
  obtain ⟨j,l,at_,mem⟩ := located (seen _ node)
  obtain ⟨_,_,_,_,eq,place⟩ := readAt at_ mem read
  cases Option.some.inj (h.symm.trans eq)
  rcases place with ⟨rfl,_⟩|⟨_,bad⟩
  · exact ⟨l,at_,mem⟩
  exact (ne bad).elim

/-- Even if its spelling coincides with the declaration, the clause
item belongs to the written body. -/
theorem itemAt (a : Settled o) (h : o.c = some d)
    (read : Reads o.l.program d.item k) : AtLevel o d.prop.body d.item := by
  obtain ⟨tr,hit,_⟩ := tree a h
  obtain ⟨j,l,at_,mem⟩ := located hit
  obtain ⟨_,_,_,_,eq,place⟩ := readAt at_ mem read
  cases Option.some.inj (h.symm.trans eq)
  rcases place with ⟨_,_,_,call⟩|⟨rfl,_⟩
  · exact ((covers tr h call read).2 rfl).elim
  exact ⟨l,at_,mem⟩

end RustM4.Sheet.SourceSheetAnswers
