import Proofs.M4.SourceEnteringClones

/-! What a copied body holds when the copier closes it: the copies of its two lists, of
its members and of its arms, each in the old order. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses materialization.copy
open RustM2 (Iter Rest more exhausted rest_start)

variable {g h : graph.Graph} {c : Copies}

private theorem past {α : Type} {xs ys : List α} (keep : xs <+: ys) {k : Nat} {x : α}
    (read : xs[k]? = some x) : ys[k]? = some x := by
  obtain ⟨_,eq⟩ := keep
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose,read]

/-- A member and its copy. -/
def Declared (c : Copies) (g h : graph.Graph) (j : graph.Instance) (m k : graph.Member) : Prop :=
  ∃ p q, g.members.val[m.val]? = some p ∧ h.members.val[k.val]? = some q ∧ q.owner = j ∧
    Copies.body c p.body = .ok q.body

private theorem declared_loop (aligned : Ownership.Aligned c.bodies) {P : graph.Instance → Prop}
    {j : graph.Instance} {ms : List graph.Member} {it : Iter graph.Member}
    {g : graph.Graph} {b : graph.Algorithm} (left : Rest it ms)
    (target : g.bodies.val[j.val]? = some b)
    (members : ∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p ∧
      ∀ i, Copies.body c p.body = .ok i → P i)
    (room : g.members.val.length + ms.length ≤ Usize.max)
    (width : b.properties.val.length + ms.length ≤ Usize.max) :
    ∃ h v ks, Copies.declarations_loop it c g j = .ok h ∧
      h = {g with members := h.members, bodies := h.bodies} ∧
      g.members.val <+: h.members.val ∧
      h.members.val.length = g.members.val.length + ms.length ∧
      h.bodies.val.length = g.bodies.val.length ∧
      h.bodies.val[j.val]? = some {b with properties := v} ∧
      v.val = b.properties.val ++ ks ∧ List.Forall₂ (Declared c g h j) ms ks ∧
      (∀ q ∈ h.members.val, q ∈ g.members.val ∨ P q.body) ∧
      ∀ k : graph.Instance, k ≠ j → h.bodies.val[k.val]? = g.bodies.val[k.val]? := by
  induction ms generalizing it g b with
  | nil =>
    rw [Copies.declarations_loop,exhausted left,bind_ok]
    exact ⟨g,b.properties,[],rfl,rfl,List.prefix_rfl,rfl,rfl,target,by simp,.nil,fun _ m => .inl m,
      fun _ _ => rfl⟩
  | cons m ms ih =>
    obtain ⟨_,get,left⟩ := more left
    obtain ⟨p,read,own⟩ := members m List.mem_cons_self
    obtain ⟨body,copy⟩ := copy_body aligned p.body
    rw [List.length_cons] at room width
    obtain ⟨key,t,run,step⟩ :=
      Lowering.declare (p := {p with owner := j, body}) target (by omega) (by omega)
    obtain ⟨w,slot,grown⟩ := step.owner
    have wide : g.members.val <+: t.members.val := ⟨_,step.members.symm⟩
    have later : ∀ n ∈ ms, ∃ q, t.members.val[n.val]? = some q ∧
        ∀ i, Copies.body c q.body = .ok i → P i := fun n mem => by
      obtain ⟨q,seen,fine⟩ := members n (List.mem_cons_of_mem _ mem)
      exact ⟨q,past wide seen,fine⟩
    obtain ⟨h,v,ks,loop,frame,old,count,size,last,first,each,sound,other⟩ := ih left slot later
      (by simp [step.members];omega) (by simp [grown];omega)
    refine ⟨h,v,key :: ks,?_,frame.trans (congrArg (fun z : graph.Graph =>
        {z with members := h.members, bodies := h.bodies}) step.frame),
      wide.trans old,by simp [count,step.members];omega,
      size.trans step.length,last,by simp [first,grown],
      .cons ⟨p,{p with owner := j, body},read,past old ?_,rfl,copy⟩ ?_,?_,
      fun k ne => (other k ne).trans (step.other k ne)⟩
    · rw [Copies.declarations_loop,get,bind_ok]
      change Aeneas.Std.bind (graph.Graph.property g m) _ = _
      rw [(Admit.property_iff ..).mpr read,bind_ok,copy,bind_ok,run,bind_ok]
      exact loop
    · rw [step.members,step.key,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    · refine ((List.forall₂_and_left _ _).mpr ⟨fun n mem =>
        members n (List.mem_cons_of_mem _ mem),each⟩).imp ?_
      rintro n k ⟨⟨q,seen,_⟩,x,y,at_,rest⟩
      cases Option.some.inj ((past wide seen).symm.trans at_)
      exact ⟨_,y,seen,rest⟩
    intro q mem
    rcases sound q mem with fine | fine
    · rw [step.members] at fine
      rcases List.mem_append.mp fine with fine | fine
      · exact .inl fine
      cases List.mem_singleton.mp fine
      exact .inr (own _ copy)
    exact .inr fine

/-- The number of lists that one more copy of a list adds. -/
theorem bundle_count {r s : graph.Rows} (nodes : Ownership.Aligned c.nodes)
    (room : ListRoom g r) (call : Copies.bundle c g r = .ok (s,h)) :
    h.rows.val.length = g.rows.val.length + row_slots r := by
  obtain ⟨k,x,run,ok⟩ := source_copy_bundle nodes (fun nz => (room nz).1) (fun nz => (room nz).2)
  cases Result.ok_injective (run.symm.trans call)
  rcases ok with ⟨zero,_,rfl⟩ | ⟨some,_,_,_,_,_,rows,_⟩
  · simp [row_slots,zero]
  simp [row_slots,some,rows]

/-- A closed body next to its source. -/
structure Sealed (c : Copies) (g h : graph.Graph) (o : materialization.Original)
    (j : graph.Instance) (a b : graph.Algorithm) (us vs : List graph.Node) (y : graph.Algorithm) :
    Prop where
  place : h.bodies.val[j.val]? = some y
  kind : y.kind = o.kind
  parameters : y.parameters = o.parameters
  parent : y.parent = b.parent
  opens : ∃ ws, h.rows.val[y.opens.val]? = some ws ∧ List.Forall₂ (Placed c) us ws.val
  output : ∃ ws, h.rows.val[y.output.val]? = some ws ∧ List.Forall₂ (Placed c) vs ws.val
  arms : List.Forall₂ (fun x z : graph.Arm => z = {x with body := z.body} ∧
    Copies.body c x.body = .ok z.body) a.arms.val y.arms.val
  properties : List.Forall₂ (Declared c g h j) a.properties.val y.properties.val

theorem close_image {P : graph.Instance → Prop} {i j : graph.Instance}
    {o : materialization.Original} {a b : graph.Algorithm}
    {text : Slice materialization.Original} {us vs : alloc.vec.Vec graph.Node}
    (ok : CopyIndex g c) (saved : text.val[i.val]? = some o)
    (source : g.bodies.val[i.val]? = some a) (mapped : Housed c i j)
    (target : g.bodies.val[j.val]? = some b) (fresh : b.properties.val = [])
    (opens : g.rows.val[o.opens.val]? = some us) (output : g.rows.val[o.output.val]? = some vs)
    (space : g.rows.val.length + row_slots o.opens + row_slots o.output ≤ Usize.max)
    (placed : ∀ n ∈ us.val ++ vs.val, ∃ m, Placed c n m)
    (empty : Ownership.containsRows g 0#usize [])
    (members : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p ∧
      ∀ i, Copies.body c p.body = .ok i → P i)
    (room : g.members.val.length + a.properties.val.length ≤ Usize.max) :
    ∃ h y, Copies.close c g text i = .ok (c,h) ∧ CopyIndex h c ∧ ClosedCopy g h o j a b ∧
      Sealed c g h o j a b us.val vs.val y ∧
      (∀ r ∈ h.rows.val, r ∈ g.rows.val ∨ ∀ y ∈ r.val, ∃ x, Placed c x y) ∧
      ∀ q ∈ h.members.val, q ∈ g.members.val ∨ P q.body := by
  have lists : CloseLists g o := ⟨fun _ => ⟨_,opens⟩,fun _ => ⟨_,output⟩,space⟩
  have width : b.properties.val.length + a.properties.val.length ≤ Usize.max := by
    rw [fresh]
    exact le_trans (by simp) room
  have plain : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p := fun m mem =>
    (members m mem).imp fun _ hit => hit.1
  obtain ⟨final,call,index,closed⟩ := copy_close ok saved source mapped target lists plain room width
  obtain ⟨_,get,spec⟩ := Ownership.indexed ok.bodies i 0#usize
  obtain rfl := (spec j).mpr mapped
  have dest : Copies.body c i = .ok j := by rw [Copies.body,get,bind_ok]
  have original : materialization.copy.written text i = .ok o := by
    simp [materialization.copy.written,RustM4.fetch,saved]
  obtain ⟨r,u,s,t,arms,assignment,first,second,shape,_,_,build,body,assign,each,_⟩ :=
    close_fields ok source lists
  have left : ListRoom g o.opens := fun nz => ⟨⟨_,opens⟩,by
    have : row_slots o.opens = 1 := ite_eq_right nz
    omega⟩
  obtain ⟨one,xs,atOpens,kids,grow⟩ := bundle_image ok.nodes empty left first opens fun n mem =>
    placed n (List.mem_append_left _ mem)
  have wide : g.rows.val <+: u.rows.val := by
    rcases grow with eq | eq
    · rw [eq]
    exact ⟨_,eq.symm⟩
  have right : ListRoom u o.output := fun nz => ⟨⟨_,past wide output⟩,by
    have := bundle_count ok.nodes left first
    have : row_slots o.output = 1 := ite_eq_right nz
    omega⟩
  obtain ⟨two,ys,atOutput,more,gain⟩ := bundle_image ok.nodes
    (empty.imp fun _ hit => ⟨past wide hit.1,hit.2⟩) right second (past wide output) fun n mem =>
      placed n (List.mem_append_right _ mem)
  have broad : u.rows.val <+: t.rows.val := by
    rcases gain with eq | eq
    · rw [eq]
    exact ⟨_,eq.symm⟩
  have atSource : t.bodies.val[i.val]? = some a := by rw [shape];exact source
  have atTarget : t.bodies.val[j.val]? = some b := by rw [shape];exact target
  have stored : t.members = g.members := by rw [shape]
  obtain ⟨v,ps,ks,declare,edit,_,_,size,updated,kept,pairs,sound,other⟩ :=
    declared_loop (P := P) ok.bodies
      (by simpa only [RustM2.deref_val] using rest_start (alloc.vec.Vec.deref a.properties))
      atTarget (by rw [stored]; exact members) (by rw [stored]; exact room) width
  have declare : Copies.declarations c t i j = .ok v := by
    change Aeneas.Std.bind (graph.Graph.body t i) _ = _
    rw [(Admit.body_iff ..).mpr atSource,bind_ok]
    simp only [copy_all,core.slice.Slice.iter,bind_ok]
    exact declare
  let y : graph.Algorithm := {b with
    kind := o.kind, parameters := o.parameters, properties := ps,
    opens := r, output := s, arms := arms, assignment := assignment}
  have run : Copies.close c g text i = .ok (c,Lowering.put v j y) := by
    simp only [Copies.close,original,dest,first,second,build,body,assign,declare,
      Lowering.edit updated,bind_ok,uncurry_apply_pair]
    rfl
  cases Result.ok_injective (run.symm.trans call)
  have rows : v.rows = t.rows := by rw [edit]
  refine ⟨_,y,call,index,closed,⟨Lowering.put_self updated _,rfl,rfl,rfl,?_,?_,?_,?_⟩,?_,?_⟩
  · refine ⟨xs,?_,kids⟩
    change v.rows.val[r.val]? = _
    rw [rows]
    exact past broad atOpens
  · refine ⟨ys,?_,more⟩
    change v.rows.val[s.val]? = _
    rw [rows]
    exact atOutput
  · exact each
  · rw [fresh,List.nil_append] at kept
    change List.Forall₂ _ a.properties.val ps.val
    rw [kept]
    refine pairs.imp ?_
    rintro m k ⟨p,q,seen,rest⟩
    rw [stored] at seen
    exact ⟨p,q,seen,rest⟩
  · intro l mem
    change l ∈ v.rows.val at mem
    rw [rows] at mem
    have copies : ∀ {ps : List graph.Node} {qs : List graph.Node},
        List.Forall₂ (Placed c) ps qs → ∀ y ∈ qs, ∃ x, Placed c x y := by
      intro ps qs all
      induction all with
      | nil => simp
      | cons hit _ ih =>
        intro y at_
        rcases List.mem_cons.mp at_ with rfl | old
        · exact ⟨_,hit⟩
        exact ih y old
    have second : l ∈ u.rows.val ∨ l = ys := by
      rcases gain with eq | eq
      · exact .inl (by rwa [eq] at mem)
      rw [eq] at mem
      exact (List.mem_append.mp mem).imp_right List.mem_singleton.mp
    rcases second with mem | rfl
    · rcases grow with eq | eq
      · exact .inl (by rwa [eq] at mem)
      rw [eq] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact .inl mem
      cases List.mem_singleton.mp mem
      exact .inr (copies kids)
    exact .inr (copies more)
  intro q mem
  change q ∈ v.members.val at mem
  rcases sound q mem with old | fine
  · rw [stored] at old
    exact .inl old
  exact .inr fine

end RustM4.Configured.SourceEntering
