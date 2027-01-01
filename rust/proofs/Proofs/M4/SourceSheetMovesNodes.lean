import Proofs.M4.SourceSheetMovesRows

/-! Child addresses in the two overlay walks. A node records the
destinations at the time of its visit. The order proof will say when
those destinations are final. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

def items (g : graph.Graph) (r : graph.Rows) : List graph.Node :=
  ((g.rows.val[r.val]?).map (·.val)).getD []

def kids (g : graph.Graph) (n : graph.Node) : List graph.Node :=
  match g.nodes.val[n.val]?.map graph.Expression.term with
  | some (.Call x arg) => x :: items g arg
  | some (.Spread x _) => [x]
  | _ => []

theorem items_eq (x : Bundle g r xs) : items g r = xs := by
  obtain ⟨_,get,rfl⟩ := x
  simp [items,get]

theorem kids_call {e f} (get : g.nodes.val[n.val]? = some e) (form : e.term = .Call f r)
    (row : Bundle g r xs) : kids g n = f :: xs := by simp [kids,get,form,items_eq row]

inductive Simple (b : graph.Graph) (n : graph.Node) : Prop where
  | flat {x} : b.nodes.val[n.val]? = some x → Flat x.term → Simple b n
  | param {x k} : b.nodes.val[n.val]? = some x → x.term = .Parameter k → Simple b n
  | call {x f r ns} : b.nodes.val[n.val]? = some x → x.term = .Call f r →
      f.val < b.nodes.val.length → Bundle b r ns →
      (∀ j ∈ ns, j.val < b.nodes.val.length) → Simple b n
  | spread {x f s} : b.nodes.val[n.val]? = some x → x.term = .Spread f s →
      f.val < b.nodes.val.length → Simple b n

theorem tame_low {key} (tame : Tame b key n) : n.val < b.nodes.val.length := by
  cases tame with
  | leaf get | call get | spread get => exact (List.getElem?_eq_some_iff.mp get).choose

theorem simple {key} (tame : Tame b key n) : Simple b n := by
  cases tame with
  | leaf get flat => exact .flat get flat
  | call get form read row each =>
    obtain ⟨_,at_,_⟩ := read
    exact .call get form (List.getElem?_eq_some_iff.mp at_).choose row
      fun _ hit => tame_low (each _ hit)
  | spread get form child => exact .spread get form (tame_low child)

def Carried (b h : graph.Graph) (f : graph.Node → graph.Node) (r t : graph.Rows) :=
  ∃ ns, Bundle b r ns ∧ Bundle h t (ns.map f) ∧ ((∀ n ∈ ns, f n = n) → t = r)

def Rebuilt (b h : graph.Graph) (f : graph.Node → graph.Node) (x y : graph.Term) : Prop :=
  match x with
  | .Call p r => ∃ t, y = .Call (f p) t ∧ Carried b h f r t
  | .Spread p s => y = .Spread (f p) s
  | .Read k => y = .Read k ∨ y = .Parameter k
  | _ => y = x

def Copy (b h : graph.Graph) (f : graph.Node → graph.Node) (n j : graph.Node) : Prop :=
  ∃ x y, b.nodes.val[n.val]? = some x ∧ h.nodes.val[j.val]? = some y ∧
    y.site = x.site ∧ y.extent = x.extent ∧ Rebuilt b h f x.term y.term

theorem Copy.low {f} (x : Copy b h f n j) : j.val < h.nodes.val.length := by
  obtain ⟨_,_,_,get,_⟩ := x
  exact (List.getElem?_eq_some_iff.mp get).choose

theorem Copy.later {f f' : graph.Node → graph.Node} (x : Copy b g f n j)
    (up : Growth g h a c) (final : ∀ i ∈ kids b n, f' i = f i) : Copy b h f' n j := by
  obtain ⟨e,y,get,read,site,extent,shape⟩ := x
  refine ⟨e,y,get,up.under.read read,site,extent,?_⟩
  simp only [kids,get,Option.map_some] at final
  generalize e.term = t at shape final ⊢
  cases t <;> try exact shape
  · obtain ⟨t,form,ns,old,row,fixed⟩ := shape
    simp only [items_eq old,List.forall_mem_cons] at final
    refine ⟨t,by rw [final.1]; exact form,ns,old,?_,?_⟩
    · rw [List.map_congr_left final.2]
      exact kept_row up.rows row
    exact fun eq => fixed fun n hit => (final.2 n hit).symm.trans (eq n hit)
  simp only [List.forall_mem_singleton] at final
  simp only [Rebuilt,final] at shape ⊢
  exact shape

/-- At most one expression and one argument vector are stored. -/
structure Built (b g : graph.Graph) (m : overlay.Map) (n j : graph.Node)
    (u : overlay.Map) (h : graph.Graph) : Prop where
  growth : Growth g h 2 (1 + (kids b n).length)
  bodies : h.bodies = g.bodies
  places : Steady m u
  copy : Copy b h (dest m) n j

private theorem append {x y} (old : g.nodes.val[n.val]? = some x)
    (ok : Host.Bounds.Term g g.bodies.val.length y)
    (run : overlay.Map.from m g n y = .ok (j,u,h)) :
    Growth g h 1 1 ∧ h.bodies = g.bodies ∧ Steady m u ∧
      h.nodes.val[j.val]? = some {x with term := y} := by
  simp only [overlay.Map.from,graph.Graph.expr,fetch,deref_val,old,bind_ok] at run
  obtain ⟨ns,push,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,assoc,run⟩ := returned run
  obtain ⟨_,stamp,run⟩ := returned run
  cases Result.ok_injective run
  have eq := Host.pushedAny push
  obtain ⟨_,_,one,_⟩ := associated assoc
  refine ⟨?_,rfl,one.trans (stamped stamp).2,by simp [eq]⟩
  have ext : Under g {g with nodes := ns} :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,⟨_,eq.symm⟩,List.prefix_rfl,List.prefix_rfl,List.prefix_rfl⟩
  refine ⟨⟨ext.stable,ext.nodes,ext.patterns,rfl⟩,ext.rows,rfl,rfl,?_,?_,?_,?_⟩
  · simp [nodeUnits,eq]; omega
  · simp [linkUnits,eq]; omega
  · simp [cells,eq]; omega
  constructor
  · intros; contradiction
  · intro e hit fresh
    change e ∈ ns.val at hit
    rw [eq] at hit
    rcases List.mem_append.mp hit with prev|last
    · exact (fresh prev).elim
    cases List.mem_singleton.mp last
    exact ext.term (.ordinary ok)
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction

private theorem unchanged {x} (st : Stored b g m) (get : b.nodes.val[n.val]? = some x)
    (shape : Rebuilt b g (dest m) x.term x.term) : Built b g m n n m g :=
  ⟨(Growth.refl _).weaken (by omega) (by omega),rfl,.refl _,
    x,x,get,st.under.read get,rfl,rfl,shape⟩

theorem children (st : Stored b g m) (plain : Simple b n)
    (run : overlay.Map.children m g n = .ok (j,u,h)) : Built b g m n j u h := by
  rw [overlay.Map.children] at run
  cases plain with
  | flat get flat =>
    rw [(Admit.expr_iff ..).mpr (st.under.read get),bind_ok] at run
    rename_i x
    generalize form : x.term = t at run flat
    cases flat <;> cases Result.ok_injective run <;> exact unchanged st get (by simp [form,Rebuilt])
  | param get form =>
    rw [(Admit.expr_iff ..).mpr (st.under.read get),bind_ok,form] at run
    cases Result.ok_injective run
    exact unchanged st get (by simp [form,Rebuilt])
  | @spread x f s get form low =>
    rw [(Admit.expr_iff ..).mpr (st.under.read get),bind_ok,form] at run
    dsimp only at run
    obtain ⟨p,read,run⟩ := returned run
    have eq := output read
    subst p
    obtain ⟨up,same,kept,hit⟩ := append (y := .Spread (dest m f) s) (st.under.read get) (st.dest_lt low) run
    exact ⟨up.weaken (by omega) (by omega),same,kept,x,_,get,hit,rfl,rfl,by rw [form]; rfl⟩
  | @call x f r ns get form low old each =>
    rw [(Admit.expr_iff ..).mpr (st.under.read get),bind_ok,form] at run
    dsimp only at run
    obtain ⟨p,read,run⟩ := returned run
    have eq := output read
    subst p
    obtain ⟨⟨t,g'⟩,write,run⟩ := returned run
    have row := bundle (kept_row st.under.rows old) (fun _ hit => st.dest_lt (each _ hit)) write
    obtain ⟨_,found,_⟩ := row.moved
    have ok : Host.Bounds.Term g' g'.bodies.val.length (.Call (dest m f) t) :=
      ⟨by rw [row.nodes]; exact st.dest_lt low,(List.getElem?_eq_some_iff.mp found).choose⟩
    obtain ⟨up,same,kept,hit⟩ := append (row.growth.under.read (st.under.read get)) ok run
    refine ⟨(row.growth.trans up).weaken le_rfl ?_,same.trans row.bodies,kept,
      x,_,get,hit,rfl,rfl,?_⟩
    · rw [kids_call get form old,List.length_cons]; omega
    rw [form]
    exact ⟨t,rfl,_,old,kept_row up.rows row.moved,fun all => (row.fixed all).1⟩

theorem detector {o : Opening} {s : Settled o} {key}
    (st : Stored o.l.program g m) (tame : Tame o.l.program key n)
    (run : overlay.Map.detector m g s.f s.u n = .ok (j,u,h)) :
    Built o.l.program g m n j u h := by
  have other : overlay.Map.detector m g s.f s.u n = overlay.Map.children m g n →
      Built o.l.program g m n j u h := fun eq => children st (simple tame) (eq ▸ run)
  cases tame with
  | call get form | spread get form =>
    apply other
    rw [overlay.Map.detector,(Admit.expr_iff ..).mpr (st.under.read get),bind_ok,form]
  | @leaf _ x get flat =>
    generalize form : x.term = term at flat
    cases flat with
    | empty | boolean =>
      apply other
      rw [overlay.Map.detector,(Admit.expr_iff ..).mpr (st.under.read get),bind_ok,form]
    | read k =>
      have read : Reads g n k := ⟨x,st.under.read get,form⟩
      by_cases point : ∃ i, Points s.f n (.Parameter i)
      · obtain ⟨i,point⟩ := point
        rw [detector_formal (a := s) read point] at run
        have safe := o.arena.terms _ (List.mem_of_getElem? get)
        rw [form] at safe
        have ok : Host.Bounds.Term g g.bodies.val.length (.Parameter k) := by
          cases st.under.term safe with
          | ordinary addr => exact addr
        obtain ⟨up,same,kept,hit⟩ := append (st.under.read get) ok run
        exact ⟨up.weaken (by omega) (by omega),same,kept,x,_,get,hit,rfl,rfl,
          by rw [form]; exact Or.inr rfl⟩
      rw [overlay.Map.detector,(Admit.expr_iff ..).mpr (st.under.read get),bind_ok,form] at run
      simp only [«structure».Facts.reference,fetch,deref_val,bind_ok] at run
      cases ref : s.f.references.val[n.val]? with
      | none => simp [ref] at run
      | some r =>
        rw [ref] at run
        cases res : r.resolution with
        | Parameter i => exact (point ⟨i,r,ref,res⟩).elim
        | _ =>
          simp only [res,bind_ok,Bool.false_eq_true,↓reduceIte] at run
          exact children st (.flat get (form ▸ Flat.read k)) run

end RustM4.Sheet.SourceSheetMoves
