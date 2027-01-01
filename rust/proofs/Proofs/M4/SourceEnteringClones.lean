import Proofs.M4.SourceEnteringImage

/-! The bodies that the copier adds. Each one is an instance of its source that lists
nothing yet, two sources never share one, and nothing else is added to the table. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses materialization.copy
open RustM2 (Iter Rest more exhausted rest_start)

/-- Another instance of a body before its contents are written. -/
def blank (x : graph.Algorithm) : graph.Algorithm :=
  {x with identity := x.written, opens := 0#usize, properties := alloc.vec.Vec.new graph.Member,
          output := 0#usize, arms := alloc.vec.Vec.new graph.Arm}

variable {g h t : graph.Graph} {c d u : Copies} {xs : List materialization.copy.Task}
  {js ks : List graph.Instance} {i : graph.Instance} {a : graph.Algorithm}

structure Cloned (g : graph.Graph) (c : Copies) (h : graph.Graph) (d : Copies)
    (js : List graph.Instance) : Prop where
  entries : ∀ i j, Housed d i j → Housed c i j ∨ i ∈ js ∧ g.bodies.val.length ≤ j.val ∧
    ∃ x, g.bodies.val[i.val]? = some x ∧ h.bodies.val[j.val]? = some (blank x)
  single : ∀ i k j : graph.Instance, g.bodies.val.length ≤ j.val →
    Housed d i j → Housed d k j → i = k
  onto : ∀ k, g.bodies.val.length ≤ k → k < h.bodies.val.length →
    ∃ i j : graph.Instance, j.val = k ∧ Housed d i j

theorem Cloned.same (ok : CopyState g c) : Cloned g c g c [] :=
  ⟨fun _ _ hit => .inl hit,fun _ _ j high hit => absurd (ok.targets _ j hit) (Nat.not_lt.mpr high),
    fun _ low high => absurd high (Nat.not_lt.mpr low)⟩

private theorem past (keep : g.bodies.val <+: h.bodies.val) {k : Nat} {x : graph.Algorithm}
    (read : g.bodies.val[k]? = some x) : h.bodies.val[k]? = some x := by
  obtain ⟨_,eq⟩ := keep
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose,read]

theorem Cloned.trans (one : Cloned g c h d js) (two : Cloned h d t u ks)
    (first : Enqueued g c h d xs js)
    (next : Enqueued h d t u (js.reverse.map materialization.copy.Task.Body ++ xs) ks)
    (read : ∀ i ∈ ks, ∃ a, g.bodies.val[i.val]? = some a) : Cloned g c t u (js ++ ks) := by
  have grow : g.bodies.val.length ≤ h.bodies.val.length := first.prefixBefore.length_le
  refine ⟨?_,?_,?_⟩
  · intro i j hit
    rcases two.entries i j hit with old | ⟨mem,high,x,source,place⟩
    · rcases one.entries i j old with older | ⟨mem,high,x,source,place⟩
      · exact .inl older
      exact .inr ⟨List.mem_append_left _ mem,high,x,source,past next.prefixBefore place⟩
    obtain ⟨y,get⟩ := read i mem
    cases Option.some.inj ((past first.prefixBefore get).symm.trans source)
    exact .inr ⟨List.mem_append_right _ mem,grow.trans high,_,get,place⟩
  · intro i k j high left right
    by_cases low : j.val < h.bodies.val.length
    · rcases two.entries i j left with left | ⟨_,far,_⟩
      · rcases two.entries k j right with right | ⟨_,far,_⟩
        · exact one.single i k j high left right
        omega
      omega
    exact two.single i k j (Nat.le_of_not_lt low) left right
  intro k low high
  by_cases early : k < h.bodies.val.length
  · obtain ⟨i,j,eq,hit⟩ := one.onto k low early
    exact ⟨i,j,eq,next.old _ _ hit⟩
  exact two.onto k (Nat.le_of_not_lt early) high

private theorem reach_clone (ok : CopyState g c) (work : Stack c.work xs)
    (read : g.bodies.val[i.val]? = some a) (room : g.bodies.val.length < Usize.max)
    (tasks : xs.length < Usize.max) :
    ∃ d h js, Copies.reach c g i = .ok (d,h) ∧ Enqueued g c h d xs js ∧ Cloned g c h d js ∧
      js.Sublist [i] ∧ ∃ j, Housed d i j := by
  obtain ⟨d,h,js,call,step,sub,found⟩ := reach_body ok work read room tasks
  obtain ⟨e,v,run,_,_,hit | miss⟩ := source_copy_reach ok.bodies work read ok.small room tasks
  · cases Result.ok_injective (run.symm.trans call)
    obtain ⟨rfl,rfl,_⟩ := hit
    have none : js = [] := List.eq_nil_of_length_eq_zero (by have := step.size; omega)
    subst none
    exact ⟨_,_,_,call,step,.same ok,sub,found⟩
  cases Result.ok_injective (run.symm.trans call)
  obtain ⟨absent,_,_,_,append,entries⟩ := miss
  have size := step.size
  rw [append,List.length_append,List.length_singleton] at size
  have one : js = [i] := sub.eq_of_length (by simpa using (Nat.add_left_cancel size).symm)
  subst one
  have place : (alloc.vec.Vec.len g.bodies).val = g.bodies.val.length := alloc.vec.Vec.len_val _
  refine ⟨_,_,_,call,step,⟨?_,?_,?_⟩,sub,found⟩
  · intro x j hit
    rcases (entries _ _ _).mp hit with old | ⟨rfl,_,rfl⟩
    · exact .inl old
    refine .inr ⟨List.mem_singleton_self _,place.ge,a,read,?_⟩
    rw [append,place,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · intro x y j high left right
    rcases (entries _ _ _).mp left with old | ⟨rfl,_⟩
    · exact absurd (ok.targets _ _ old) (Nat.not_lt.mpr high)
    rcases (entries _ _ _).mp right with old | ⟨rfl,_⟩
    · exact absurd (ok.targets _ _ old) (Nat.not_lt.mpr high)
    rfl
  intro k low high
  rw [append,List.length_append,List.length_singleton] at high
  exact ⟨i,_,place.trans (by omega),(entries _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩

private theorem inner_clone (ok : CopyState g c) (work : Stack c.work xs)
    (read : g.bodies.val[i.val]? = some a) (room : g.bodies.val.length < Usize.max)
    (tasks : xs.length < Usize.max) :
    ∃ d h js, Copies.inner c g i = .ok (d,h) ∧ Enqueued g c h d xs js ∧ Cloned g c h d js ∧
      js.Sublist [i] ∧ (a.module = none → ∃ j, Housed d i j) := by
  rw [Copies.inner,(Admit.body_iff ..).mpr read,bind_ok]
  cases flag : a.module with
  | none =>
    obtain ⟨d,h,js,call,step,new,sub,found⟩ := reach_clone ok work read room tasks
    exact ⟨d,h,js,call,step,new,sub,fun _ => found⟩
  | some => exact ⟨_,_,[],rfl,.same ok work,.same ok,List.nil_sublist _,by simp⟩

/-- The loops over the roots and over the bodies inside another one. -/
private theorem clones (nested : Bool) {it : Iter graph.Instance} {is₀ : List graph.Instance}
    (tail : Rest it is₀) (ok : CopyState g c) (work : Stack c.work xs)
    (read : ∀ i ∈ is₀, ∃ a, g.bodies.val[i.val]? = some a)
    (room : g.bodies.val.length + is₀.length ≤ Usize.max)
    (tasks : xs.length + is₀.length ≤ Usize.max) :
    ∃ d h js, (if nested then Copies.enter_loop it c g = .ok (d,h)
        else Copies.of_loop0 it g c = .ok (h,d)) ∧
      Enqueued g c h d xs js ∧ Cloned g c h d js ∧ js.Sublist is₀ ∧ js.Nodup ∧
      ∀ i ∈ is₀, ∀ a, g.bodies.val[i.val]? = some a → nested = false ∨ a.module = none →
        ∃ j, Housed d i j := by
  induction is₀ generalizing it g c xs with
  | nil =>
    refine ⟨c,g,[],?_,.same ok work,.same ok,.refl _,.nil,by simp⟩
    cases nested
    · rw [ite_eq_right (by decide),Copies.of_loop0,exhausted tail,bind_ok]; rfl
    rw [ite_eq_left rfl,Copies.enter_loop,exhausted tail,bind_ok]; rfl
  | cons i is₀ ih =>
    obtain ⟨it',get,rest⟩ := more tail
    obtain ⟨a,first⟩ := read i List.mem_cons_self
    rw [List.length_cons] at room tasks
    obtain ⟨d,h,js,call,step,new,sub,hit⟩ :
        ∃ d h js, (if nested then Copies.inner c g i else Copies.reach c g i) = .ok (d,h) ∧
          Enqueued g c h d xs js ∧ Cloned g c h d js ∧ js.Sublist [i] ∧
          (nested = false ∨ a.module = none → ∃ j, Housed d i j) := by
      cases nested
      · obtain ⟨d,h,js,call,step,new,sub,hit⟩ :=
          reach_clone ok work first (by omega) (by omega)
        exact ⟨d,h,js,call,step,new,sub,fun _ => hit⟩
      obtain ⟨d,h,js,call,step,new,sub,hit⟩ := inner_clone ok work first (by omega) (by omega)
      exact ⟨d,h,js,call,step,new,sub,fun cond => hit (cond.resolve_left (by decide))⟩
    have size : js.length ≤ 1 := sub.length_le
    obtain ⟨u,t,ks,loop,final,added,kept,once,done⟩ := ih rest step.ok step.pending
      (fun j m => (read j (List.mem_cons_of_mem _ m)).imp fun _ => past step.prefixBefore)
      (by rw [step.size]; omega)
      (by simp only [List.length_append,List.length_map,List.length_reverse];omega)
    refine ⟨u,t,js ++ ks,?_,step.trans final,new.trans added step final fun j mem =>
      read j (List.mem_cons_of_mem _ (kept.subset mem)),sub.append kept,?_,?_⟩
    · cases nested
      · simp only [Bool.false_eq_true,↓reduceIte] at call loop ⊢
        rw [Copies.of_loop0,get,bind_ok]
        change Aeneas.Std.bind (Copies.reach c g i) _ = _
        rw [call,bind_ok]
        exact loop
      simp only [↓reduceIte] at call loop ⊢
      rw [Copies.enter_loop,get,bind_ok]
      change Aeneas.Std.bind (Copies.inner c g i) _ = _
      rw [call,bind_ok]
      exact loop
    · refine List.nodup_append.mpr ⟨(List.nodup_singleton i).sublist sub,once,?_⟩
      rintro j m _ h rfl
      exact (final.fresh _ h).1 (step.fresh _ m).2
    intro j mem b stored cond
    rcases List.mem_cons.mp mem with rfl | m
    · cases Option.some.inj (first.symm.trans stored)
      obtain ⟨k,old⟩ := hit cond
      exact ⟨k,final.old _ _ old⟩
    exact done j m b (past step.prefixBefore stored) cond

/-- The start of a copy of one body. -/
theorem start_clones {roots : Slice graph.Instance} (one : roots.val = [i])
    (read : g.bodies.val[i.val]? = some a) (room : g.bodies.val.length < Usize.max) :
    ∃ c d h js, Copies.new = .ok c ∧ Copies.of_loop0 ⟨roots,0⟩ g c = .ok (h,d) ∧
      CopyState g c ∧ (∀ n m, ¬Placed c n m) ∧ (∀ n m, ¬Housed c n m) ∧
      Enqueued g c h d [] js ∧ Cloned g c h d js ∧ js = [i] := by
  obtain ⟨t,make,bodies,empty,absent⟩ := Ownership.empty graph.Instance
  obtain ⟨c,new,ok,work⟩ := copy_start g
  obtain ⟨p,fresh,_⟩ := Stack.fresh materialization.copy.Task
  have shape : c.bodies = t ∧ c.nodes = t := by
    change scope.Index.new Usize = .ok t at make
    simp only [Copies.new,graph.Node,graph.Instance,make,bind_ok,fresh] at new
    cases Result.ok_injective new
    exact ⟨rfl,rfl⟩
  have rest := rest_start roots
  rw [one] at rest
  obtain ⟨d,h,js,loop,step,added,sub,once,done⟩ := clones false rest ok work
    (fun j mem => by cases List.mem_singleton.mp mem; exact ⟨a,read⟩)
    (by simpa using room) (by simpa using Nat.succ_le_of_lt (Nat.zero_lt_of_lt room))
  refine ⟨c,d,h,js,new,loop,ok,?_,?_,step,added,?_⟩
  · intro n m hit
    rw [Placed,shape.2] at hit
    cases (absent _ _ _).mpr hit
  · intro n m hit
    rw [Housed,shape.1] at hit
    cases (absent _ _ _).mpr hit
  obtain ⟨j,hit⟩ := done i (List.mem_singleton_self _) a read (.inl rfl)
  rcases added.entries i j hit with old | ⟨mem,_⟩
  · rw [Housed,shape.1] at old
    cases (absent _ _ _).mpr old
  exact sub.antisymm (List.singleton_sublist.mpr mem)

/-- Entering a body, with the instances that it adds. -/
theorem enter_clones {text : Slice materialization.Original} {o : materialization.Original}
    {v w : alloc.vec.Vec graph.Node}
    (ok : CopyState g c) (work : Stack c.work xs) (saved : text.val[i.val]? = some o)
    (output : g.rows.val[o.output.val]? = some v) (opens : g.rows.val[o.opens.val]? = some w)
    (read : g.bodies.val[i.val]? = some a)
    (members : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p)
    (children : ∀ j ∈ nested_bodies g a, ∃ b, g.bodies.val[j.val]? = some b)
    (room : g.bodies.val.length + a.properties.val.length + a.arms.val.length ≤ Usize.max)
    (space : xs.length + 1 + v.val.length + w.val.length + (nested_bodies g a).length ≤ Usize.max) :
    ∃ d h js, Copies.enter c g text i = .ok (d,h) ∧
      Enqueued g c h d (w.val.map materialization.copy.Task.Visit ++
          v.val.map materialization.copy.Task.Visit ++ .Close i :: xs) js ∧ Cloned g c h d js ∧
      js.Sublist (nested_bodies g a) ∧ js.Nodup ∧
      ∀ j ∈ nested_bodies g a, ∀ b, g.bodies.val[j.val]? = some b → b.module = none →
        ∃ k, Housed d j k := by
  obtain ⟨p,it,stack,tail,run⟩ :=
    enter_children saved output opens work (by omega) read members (by omega)
  have short : g.bodies.val.length + (nested_bodies g a).length ≤ Usize.max := by
    rw [nested_bodies,List.length_append,List.length_map]
    have := List.length_filterMap_le (fun m => g.members.val[m.val]?.map (·.body)) a.properties.val
    omega
  have tasks : (w.val.map materialization.copy.Task.Visit ++
          v.val.map materialization.copy.Task.Visit ++ .Close i :: xs).length +
          (nested_bodies g a).length ≤ Usize.max := by
    simp only [List.length_append,List.length_map,List.length_cons]
    omega
  have ready : CopyState g {c with work := p} :=
    ⟨⟨ok.nodes,ok.bodies,ok.unique,ok.pairs⟩,ok.small,ok.targets⟩
  obtain ⟨d,h,js,loop,final,added,subset,once,mapped⟩ :=
    clones true tail ready stack children short tasks
  exact ⟨d,h,js,run.trans loop,⟨final.ok,final.frame,final.table,final.prefixBefore,final.size,
    final.pending,final.old,final.fresh⟩,⟨added.entries,added.single,added.onto⟩,subset,once,
    fun j m b get own => mapped j m b get (.inr own)⟩

/-- Visiting a block, with the instance that it may add. -/
theorem block_clone {n : graph.Node} {e : graph.Expression} (ok : CopyState g c)
    (call : Copies.visit c g n = .ok (d,h)) (read : g.nodes.val[n.val]? = some e)
    (absent : ¬∃ k, Placed c n k) (term : e.term = .Block i)
    (body : g.bodies.val[i.val]? = some a) (work : Stack c.work xs)
    (room : g.bodies.val.length < Usize.max) (tasks : xs.length + 2 ≤ Usize.max) :
    ∃ js, Enqueued g c h d (.Leave n :: xs) js ∧ Cloned g c h d js ∧ js.Sublist [i] ∧
      (a.module = none → ∃ j, Housed d i j) := by
  obtain ⟨w,push,stack⟩ := Stack.push work (.Leave n) (by omega)
  have next : CopyState g {c with work := w} :=
    ⟨⟨ok.nodes,ok.bodies,ok.unique,ok.pairs⟩,ok.small,ok.targets⟩
  obtain ⟨u,t,js,inner,step,added,sub,found⟩ := inner_clone next stack body room
    (by simp only [List.length_cons]; omega)
  obtain ⟨o,get,spec⟩ := Ownership.indexed ok.nodes n 0#usize
  cases o with
  | some k => exact absurd ⟨k,(spec k).mp rfl⟩ absent
  | none =>
    have run : Copies.visit c g n = .ok (u,t) := by
      simp [Copies.visit,get,push,(Admit.expr_iff ..).mpr read,term,inner]
    cases Result.ok_injective (run.symm.trans call)
    exact ⟨js,⟨step.ok,step.frame,step.table,step.prefixBefore,step.size,step.pending,
      step.old,step.fresh⟩,⟨added.entries,added.single,added.onto⟩,sub,found⟩

end RustM4.Configured.SourceEntering
