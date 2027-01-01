import Proofs.M4.SourceSheetMovesNodes

/-! A reverse scan of recorded expressions. Keep the actual visit
between graph and map prefixes. A child address already has its
final value if the remaining prefix cannot write it. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

abbrev Test := overlay.Map → graph.Graph → graph.Node → graph.Node → overlay.Map → graph.Graph → Prop

def Encounter (P : Test) (m : overlay.Map) (g : graph.Graph) (n j : graph.Node)
    (u : overlay.Map) (h : graph.Graph) : Prop :=
  ∃ x d y e, Kept g d ∧ Origins m x ∧ P x d n j y e ∧ Kept e h ∧ Origins y u

def InOrder (b : graph.Graph) (xs : List graph.Node) : Prop :=
  ∀ pre n post, xs = pre ++ n :: post → ∀ i ∈ kids b n, i ∉ pre ++ [n]

def cost (b : graph.Graph) (xs : List graph.Node) : Nat :=
  (xs.map fun n => 1 + (kids b n).length).sum

structure Scan (P : Test) (b : graph.Graph) (xs : List graph.Node)
    (m : overlay.Map) (g : graph.Graph) (u : overlay.Map) (h : graph.Graph) : Prop where
  growth : Growth g h (2*xs.length) (cost b xs)
  bodies : h.bodies = g.bodies
  stored : Stored b h u
  origins : Origins m u
  fixed : ∀ i : graph.Node, i.val < b.nodes.val.length → i ∉ xs → dest u i = dest m i
  seen : ∀ i ∈ xs, Encounter P m g i (dest u i) u h
  copies : InOrder b xs → ∀ i ∈ xs, Copy b h (dest u) i (dest u i)

variable {P : Test}

theorem Scan.nil (P : Test) (st : Stored b g m) : Scan P b [] m g m g :=
  ⟨by simpa [cost] using Growth.refl g,rfl,st,(Steady.refl _).origins,
    by simp,by simp,by simp⟩

/-- Only the visited place can receive a different destination. -/
structure Change (b : graph.Graph) (m : overlay.Map) (g : graph.Graph)
    (n j : graph.Node) (u : overlay.Map) (h : graph.Graph) : Prop where
  stored : Stored b h u
  origins : Origins m u
  set : dest u n = j
  other : ∀ i : graph.Node, i.val < b.nodes.val.length → i ≠ n → dest u i = dest m i

theorem changed {w : overlay.Map} {p q : overlay.Place}
    (st : Stored b g m) (x : Built b g m n j w h)
    (at_ : w.places.val[n.val]? = some p)
    (put : u.places.val = w.places.val.set n.val q) (out : q.rewritten = j)
    (same : q.origin = p.origin) : Change b m g n j u h := by
  have next := st.later x.growth x.places
  have now : u.places.val[n.val]? = some q := by
    rw [put,List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).choose]
  have keep : ∀ i : graph.Node, i ≠ n → u.places.val[i.val]? = w.places.val[i.val]? :=
    fun i ne => by rw [put,List.getElem?_set_ne fun h => ne (UScalar.eq_of_val_eq h.symm)]
  refine ⟨⟨next.under,?_⟩,origins_trans x.places.origins ?_,by simp [dest,now,out],?_⟩
  · intro i low
    by_cases eq : i = n
    · exact ⟨q,eq ▸ now,by rw [out]; exact x.copy.low⟩
    rw [keep i eq]
    exact next.places i low
  · intro i r get
    by_cases eq : n.val = i
    · subst i
      cases Option.some.inj (get.symm.trans at_)
      exact ⟨q,now,same⟩
    exact ⟨r,by rw [put,List.getElem?_set_ne eq]; exact get,rfl⟩
  intro i low ne
  rw [← dest_steady st x.places low]
  simp only [dest,keep i ne]

theorem Scan.snoc {w v' : overlay.Map} {d : graph.Graph}
    (children : ∀ i ∈ kids b n, i.val < b.nodes.val.length)
    (step : P m g n j w d) (x : Built b g m n j w d)
    (update : Change b m g n j v' d) (later : Origins w v')
    (rest : Scan P b xs v' d u h) : Scan P b (xs ++ [n]) m g u h := by
  have same := x.growth
  have grown := rest.growth
  have further : ∀ i ∈ xs, Encounter P m g i (dest u i) u h := by
    intro i mem
    obtain ⟨_,_,_,_,first,pre,visit,last,post⟩ := rest.seen i mem
    exact ⟨_,_,_,_,same.kept.trans first,origins_trans update.origins pre,visit,last,post⟩
  refine ⟨(same.trans grown).weaken (by simp; omega) (by simp [cost]; omega),
    rest.bodies.trans x.bodies,rest.stored,origins_trans update.origins rest.origins,?_,?_,?_⟩
  · intro i low fresh
    simp only [List.mem_append,List.mem_singleton,not_or] at fresh
    exact (rest.fixed i low fresh.1).trans (update.other i low fresh.2)
  · intro i mem
    by_cases prev : i ∈ xs
    · exact further i prev
    have eq := List.mem_singleton.mp ((List.mem_append.mp mem).resolve_left prev)
    subst i
    have low : n.val < b.nodes.val.length := by
      obtain ⟨_,_,at_,_⟩ := x.copy
      exact (List.getElem?_eq_some_iff.mp at_).choose
    rw [rest.fixed n low prev,update.set]
    exact ⟨m,g,w,d,.refl _,(Steady.refl _).origins,step,grown.kept,
      origins_trans later rest.origins⟩
  intro order i mem
  have early : InOrder b xs := by
    intro pre k post eq
    exact order pre k (post ++ [n]) (by rw [eq]; simp)
  rcases List.mem_append.mp mem with prev|last
  · exact rest.copies early i prev
  have eq := List.mem_singleton.mp last
  subst n
  by_cases prev : i ∈ xs
  · exact rest.copies early i prev
  have low : i.val < b.nodes.val.length := by
    obtain ⟨_,_,at_,_⟩ := x.copy
    exact (List.getElem?_eq_some_iff.mp at_).choose
  rw [rest.fixed i low prev,update.set]
  apply x.copy.later grown
  intro k hit
  have out := order xs i [] rfl k hit
  simp only [List.mem_append,List.mem_singleton,not_or] at out
  exact (rest.fixed k (children k hit) out.1).trans (update.other k (children k hit) out.2)

theorem kids_low (plain : Simple b n) : ∀ i ∈ kids b n, i.val < b.nodes.val.length := by
  cases plain with
  | @flat e at_ form =>
    generalize eq : e.term = t at form
    cases form <;> simp [kids,at_,eq]
  | param at_ form => simp [kids,at_,form]
  | spread at_ form low => simpa [kids,at_,form] using low
  | call at_ form low row each =>
    rw [kids_call at_ form row,List.forall_mem_cons]
    exact ⟨low,each⟩

variable {o : Opening}

def Detect (s : Settled o) : Test :=
  fun m g n j u h => overlay.Map.detector m g s.f s.u n = .ok (j,u,h)

set_option maxHeartbeats 800000 in
private theorem reverse_scan {s : Settled o} {key} {vs : alloc.vec.Vec graph.Node}
    (tame : ∀ n ∈ vs.val, Tame o.l.program key n) :
    ∀ (k : Nat) (i : Usize) m g, i.val = k → k ≤ vs.val.length → Stored o.l.program g m →
      overlay.Map.level_loop0 m g s.f s.u vs i = .ok (u,h) →
      Scan (Detect s) o.l.program (vs.val.take k) m g u h := by
  intro k
  induction k with
  | zero =>
    intro i m g low _ st run
    rw [overlay.Map.level_loop0,ite_eq_right (by scalar_tac)] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact Scan.nil _ st
  | succ k ih =>
    intro i m g size le st run
    rw [overlay.Map.level_loop0,ite_eq_left (by scalar_tac)] at run
    have sub : (core.num.Usize.saturating_sub i 1#usize).val = k := by simp [RustM3.sub_val,size]
    have read := List.getElem?_eq_getElem (show k < vs.val.length by omega)
    let n := vs.val[k]
    simp only [lift,bind_ok,fetch,deref_val,sub,read] at run
    obtain ⟨⟨new,v,d⟩,step,run⟩ := returned run
    have tiny := tame n (List.mem_of_getElem? read)
    have built := detector (s := s) st tiny step
    simp only [uncurry_apply_pair] at run
    obtain ⟨opt,_,run⟩ := returned run
    obtain ⟨⟨v',z⟩,pick,last⟩ := returned run
    have equal : v'.places = v.places ∧ z = new := by
      cases opt with
      | none =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
        exact ⟨rfl,rfl⟩
      | some o =>
        obtain ⟨⟨_,_⟩,_,pick⟩ := returned pick
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
        exact ⟨rfl,rfl⟩
    obtain ⟨places,rfl⟩ := equal
    obtain ⟨_,old,_⟩ := st.places n (tame_low tiny)
    obtain ⟨p,now,_⟩ := built.places _ _ old
    simp only [alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,
      Configured.SourceScheduledRewriting.place_edit,places] at last
    change v.places.val[vs.val[k].val]? = some p at now
    simp only [now,bind_ok] at last
    obtain ⟨v₂,replace,run⟩ := returned last
    obtain ⟨p',at_,put⟩ := replaced_entry replace
    have low := (List.getElem?_eq_some_iff.mp now).choose
    change (RustM3.write v.places n {p with detected := z}).val[n.val]? = some p' at at_
    change v₂.places.val = (RustM3.write v.places n {p with detected := z}).val.set n.val _ at put
    rw [RustM3.write_val,List.getElem?_set_self low] at at_
    cases Option.some.inj at_
    rw [RustM3.write_val,List.set_set] at put
    have mark := changed st built now put rfl rfl
    have later : Origins v v₂ := by
      intro i q get
      rw [put]
      by_cases eq : n.val = i
      · subst i
        cases Option.some.inj (now.symm.trans get)
        exact ⟨_,List.getElem?_set_self low,rfl⟩
      exact ⟨_,by rw [List.getElem?_set_ne eq]; exact get,rfl⟩
    rw [List.take_add_one,read]
    exact Scan.snoc (kids_low (simple tiny)) step built mark later
      (ih _ _ _ sub (by omega) mark.stored run)

theorem detect_scan {s : Settled o} {key} {vs : alloc.vec.Vec graph.Node}
    (tame : ∀ n ∈ vs.val, Tame o.l.program key n) (st : Stored o.l.program g m)
    (run : overlay.Map.level_loop0 m g s.f s.u vs (alloc.vec.Vec.len vs) = .ok (u,h)) :
    Scan (Detect s) o.l.program vs.val m g u h := by
  simpa only [List.take_length] using
    reverse_scan (s := s) tame vs.val.length _ m g rfl le_rfl st run

end RustM4.Sheet.SourceSheetMoves
