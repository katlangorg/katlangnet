import Proofs.M4.SourceClauseArrivalZone

/-! Closure through tag writes, resolution of cached sites and
disjoint extension by a newly discovered document. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceImage SourceLocating SourceAdmission

variable {g h : graph.Graph} {B C : graph.Instance → Prop} {N M : graph.Node → Prop}
  {id : graph.Instance}

def Clear (g : graph.Graph) (B : graph.Instance → Prop) (i : graph.Instance) := B i ∧ ¬Child g i

def Back (g h : graph.Graph) :=
  ∀ i : graph.Instance, i.val < g.bodies.val.length → Child h i → Child g i

theorem Zone.clear (zone : Zone g B N) (back : Back g h) (safe : Clear g B id) : Clear h B id := by
  obtain ⟨_,read,_⟩ := zone.area.body _ safe.1
  exact ⟨safe.1,fun hit => safe.2 (back _ (List.getElem?_eq_some_iff.mp read).choose hit)⟩

private theorem Zone.move (zone : Zone g B N) (back : Back g h)
    (bodies : ∀ (i : graph.Instance) x, g.bodies.val[i.val]? = some x →
      ∃ y, h.bodies.val[i.val]? = some y ∧ y.kind = x.kind ∧ y.properties = x.properties ∧
        y.arms = x.arms ∧ y.opens = x.opens ∧ y.output = x.output)
    (rows : Lowering.Keeps g.rows.val h.rows.val)
    (members : ∀ (m : graph.Member) p, g.members.val[m.val]? = some p →
      ∃ q, h.members.val[m.val]? = some q ∧ (q = p ∨ Clear h B q.body))
    (nodes : ∀ (n : graph.Node) e, g.nodes.val[n.val]? = some e →
      ∃ x, h.nodes.val[n.val]? = some x ∧ (x = e ∨ ∃ i, x.term = .Block i ∧ Clear h B i))
    (kept : ∀ e xs, children g e = some xs → children h e = some xs) :
    Zone h B N := by
  have prop : ∀ i x, B i → h.bodies.val[i.val]? = some x → ∀ m ∈ x.properties.val,
      ∃ p, h.members.val[m.val]? = some p ∧ Clear h B p.body := by
    intro i a here get m hit
    obtain ⟨x,read,good⟩ := zone.area.body _ here
    obtain ⟨_,at_,_,ps,_⟩ := bodies i x read
    cases Option.some.inj (at_.symm.trans get)
    rw [ps] at hit
    obtain ⟨p,seen,live⟩ := good.members m hit
    obtain ⟨q,now,eq|safe⟩ := members m p seen
    · subst q
      exact ⟨_,now,zone.clear back ⟨live,zone.property i _ here read m hit p seen⟩⟩
    exact ⟨_,now,safe⟩
  have visit : ∀ n, N n → ∃ e xs, h.nodes.val[n.val]? = some e ∧ children h e.term = some xs ∧
      (∀ x ∈ xs, N x.1) ∧ ∀ i, e.term = .Block i → Clear h B i := by
    intro n here
    obtain ⟨e,xs,read,order,all,enter⟩ := zone.area.node _ here
    obtain ⟨x,get,rfl|⟨i,form,free⟩⟩ := nodes n e read
    · exact ⟨_,_,get,kept _ _ order,all,
        fun i eq => zone.clear back ⟨enter i eq,zone.block n _ here read i eq⟩⟩
    refine ⟨_,[],get,by rw [form]; rfl,by simp,?_⟩
    intro j eq
    cases form.symm.trans eq
    exact free
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i here
    obtain ⟨x,read,good⟩ := zone.area.body _ here
    obtain ⟨y,get,kind,_,arms,opens,output⟩ := bodies i x read
    obtain ⟨v,left,blank,all⟩ := good.opens
    obtain ⟨w,right,each⟩ := good.output
    refine ⟨y,get,⟨v,opens ▸ rows _ _ left,fun eq => blank (kind.symm.trans eq),all⟩,
      ⟨w,output ▸ rows _ _ right,each⟩,fun eq b hit => good.arms (kind.symm.trans eq)
        b (arms ▸ hit),fun m hit => ?_⟩
    obtain ⟨p,entry,live,_⟩ := prop i _ here get m hit
    exact ⟨p,entry,live⟩
  · intro n here
    obtain ⟨e,xs,read,order,all,enter⟩ := visit n here
    exact ⟨_,_,read,order,all,fun i eq => (enter i eq).1⟩
  · intro i x here get m hit p read
    obtain ⟨_,entry,_,clear⟩ := prop i x here get m hit
    cases Option.some.inj (read.symm.trans entry)
    exact clear
  intro n e here get i form
  obtain ⟨_,_,entry,_,_,enter⟩ := visit n here
  cases Option.some.inj (get.symm.trans entry)
  exact (enter i form).2

theorem Zone.keep (zone : Zone g B N) (back : Back g h) (stay : Preserved g h) : Zone h B N :=
  zone.move back (fun _ x get => ⟨x,stay.2.2.1 _ _ get,rfl,rfl,rfl,rfl,rfl⟩)
    stay.2.2.2.2.1 (fun _ p get => ⟨p,stay.2.1 _ _ get,.inl rfl⟩)
    (fun _ e get => ⟨e,stay.1 _ _ get,.inl rfl⟩)
    (fun e _ get => (prior% SourceEnteringClauses Configured.SourceEntering.children_kept) stay e get)

private theorem children_eq (rows : h.rows = g.rows) (links : h.links = g.links)
    (e : graph.Term) : children h e = children g e :=
  (prior% SourceEnteringClauses Configured.SourceEntering.children_same) rows links e

theorem Zone.words (zone : Zone g B N) (names : graph.Names) : Zone {g with names} B N :=
  zone.move (fun _ _ h => h) (fun _ x get => ⟨x,get,rfl,rfl,rfl,rfl,rfl⟩)
    (Lowering.Keeps.refl _) (fun _ p get => ⟨p,get,.inl rfl⟩) (fun _ e get => ⟨e,get,.inl rfl⟩)
    (fun e _ get => (children_eq (g := g) rfl rfl e).trans get)

theorem back_mark {unit} (edit : Marked g h id unit) : Back g h := by
  obtain ⟨x,bs,get,rfl,set⟩ := edit
  rintro i _ ⟨a,hit,kind,arms⟩
  change a ∈ bs.val at hit
  rw [set] at hit
  rcases List.mem_or_eq_of_mem_set hit with old|rfl
  · exact ⟨a,old,kind,arms⟩
  cases unit <;> exact ⟨x,List.mem_of_getElem? get,kind,arms⟩

theorem Zone.mark {unit} (zone : Zone g B N) (edit : Marked g h id unit) : Zone h B N := by
  have back := back_mark edit
  obtain ⟨x,bs,get,rfl,set⟩ := edit
  refine zone.move back ?_ (Lowering.Keeps.refl _) (fun _ p read => ⟨p,read,.inl rfl⟩)
    (fun _ e read => ⟨e,read,.inl rfl⟩) (fun e _ read =>
      (children_eq (g := g) rfl rfl e).trans read)
  intro j a read
  simp only [set]
  by_cases same : id.val = j.val
  · rw [←same,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose]
    rw [←same] at read
    cases Option.some.inj (get.symm.trans read)
    cases unit <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [List.getElem?_set_ne same]
  exact ⟨a,read,rfl,rfl,rfl,rfl,rfl⟩

theorem Zone.splice {node holder} (zone : Zone g B N) (safe : Clear g B id)
    (edit : Replacement g h node holder id) : Zone h B N := by
  cases holder with
  | none =>
    obtain ⟨e,ns,get,rfl,set⟩ := edit
    refine zone.move (fun _ _ h => h) (fun _ x read => ⟨x,read,rfl,rfl,rfl,rfl,rfl⟩)
      (Lowering.Keeps.refl _) (fun _ p read => ⟨p,read,.inl rfl⟩) ?_ (fun u _ read =>
        (children_eq (g := g) rfl rfl u).trans read)
    intro n x hit
    simp only [set]
    by_cases same : node.val = n.val
    · rw [←same,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose]
      exact ⟨_,rfl,.inr ⟨id,rfl,safe⟩⟩
    rw [List.getElem?_set_ne same]
    exact ⟨x,hit,.inl rfl⟩
  | some m =>
    obtain ⟨p,ms,get,rfl,set⟩ := edit
    refine zone.move (fun _ _ h => h) (fun _ x read => ⟨x,read,rfl,rfl,rfl,rfl,rfl⟩)
      (Lowering.Keeps.refl _) ?_ (fun _ e read => ⟨e,read,.inl rfl⟩) (fun u _ read =>
        (children_eq (g := g) rfl rfl u).trans read)
    intro n x hit
    simp only [set]
    by_cases same : m.val = n.val
    · rw [←same,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose]
      exact ⟨_,rfl,.inr safe⟩
    rw [List.getElem?_set_ne same]
    exact ⟨x,hit,.inl rfl⟩

private theorem Zone.lift (zone : Zone g B N) (body : ∀ i, B i → C i) (node : ∀ n, N n → M n) :
    (∀ i, B i → ∃ a, g.bodies.val[i.val]? = some a ∧ Yard g C M (fun _ => True) a) ∧
    ∀ n, N n → ∃ e xs, g.nodes.val[n.val]? = some e ∧ children g e.term = some xs ∧
      (∀ x ∈ xs, M x.1) ∧ ∀ i, e.term = .Block i → C i := by
  constructor
  · intro i hit
    obtain ⟨a,get,⟨v,left,empty,all⟩,⟨w,right,each⟩,arms,props⟩ := zone.area.body i hit
    refine ⟨_,get,⟨_,left,empty,fun n h => node n (all n h)⟩,
      ⟨_,right,fun n h => ⟨node n (each n h).1,trivial⟩⟩,
      fun kind b h => body _ (arms kind b h),fun m h => ?_⟩
    obtain ⟨_,entry,good⟩ := props m h
    exact ⟨_,entry,body _ good⟩
  intro n hit
  obtain ⟨e,xs,read,order,all,enter⟩ := zone.area.node _ hit
  exact ⟨_,_,read,order,fun x mem => node _ (all _ mem),fun i eq => body _ (enter i eq)⟩

theorem Zone.join (one : Zone g B N) (two : Zone g C M) :
    Zone g (fun i => B i ∨ C i) (fun n => N n ∨ M n) := by
  have left := one.lift (C := fun i => B i ∨ C i) (M := fun n => N n ∨ M n)
    (fun _ => Or.inl) (fun _ => Or.inl)
  have right := two.lift (C := fun i => B i ∨ C i) (M := fun n => N n ∨ M n)
    (fun _ => Or.inr) (fun _ => Or.inr)
  exact ⟨⟨fun i h => h.elim (left.1 i) (right.1 i),fun n h => h.elim (left.2 n) (right.2 n)⟩,
    fun i a h => h.elim (one.property i a) (two.property i a),
    fun n e h => h.elim (one.block n e) (two.block n e)⟩

theorem back_of (keep : Lowering.Keeps g.bodies.val h.bodies.val)
    (new : ∀ (i : graph.Instance) x, g.bodies.val.length ≤ i.val → h.bodies.val[i.val]? = some x →
      x.kind = .Family → ∀ b ∈ x.arms.val, g.bodies.val.length ≤ b.body.val) : Back g h := by
  rintro i low ⟨a,hit,kind,b,arm,rfl⟩
  obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨j,rfl⟩ := Lowering.address
    ((List.getElem?_eq_some_iff.mp read).choose.trans_le h.bodies.property)
  by_cases earlier : j.val < g.bodies.val.length
  · have old := List.getElem?_eq_getElem earlier
    cases Option.some.inj ((keep _ _ old).symm.trans read)
    exact ⟨_,List.getElem_mem earlier,kind,b,arm,rfl⟩
  exact (Nat.not_lt_of_le (new j a (Nat.le_of_not_gt earlier) read kind b arm) low).elim

end RustM4.Configured.SourceClauseArrival
