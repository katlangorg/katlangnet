import Proofs.M4.SourceCopyQueue
import Proofs.M4.SourceCopySchedule

/-! Initial roots and the children of an entered body are scheduled
by their actual iterators. At entry the saved row lists are already
on the stack when the first child is inspected. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

variable {g : graph.Graph} {c : Copies} {xs : List materialization.copy.Task}

theorem copy_start (g : graph.Graph) :
    ∃ c, Copies.new = .ok c ∧ CopyState g c ∧ Stack c.work [] := by
  obtain ⟨t,make,bodies,empty,absent⟩ := Ownership.empty graph.Instance
  obtain ⟨p,new,work⟩ := Stack.fresh materialization.copy.Task
  let c : Copies := ⟨t,t,alloc.vec.Vec.new _,p⟩
  have call : Copies.new = .ok c := by
    change scope.Index.new Usize = .ok t at make
    simp only [Copies.new,graph.Node,graph.Instance,make,bind_ok,new,c]
  have count : t.entries.val.length = 0 := by rw [empty];rfl
  refine ⟨c,call,⟨⟨bodies,bodies,?_,Nat.zero_le _⟩,count.le.trans (Nat.zero_le _),?_⟩,work⟩
  · exact count.le
  intro i j entry
  cases (absent i 0#usize j).mpr entry

theorem copy_roots {roots : Slice graph.Instance}
    (read : ∀ i ∈ roots.val, ∃ a, g.bodies.val[i.val]? = some a)
    (room : g.bodies.val.length + roots.val.length ≤ Usize.max) :
    ∃ c d h js, Copies.new = .ok c ∧
      Copies.of_loop0 ⟨roots,0⟩ g c = .ok (h,d) ∧ Enqueued g c h d [] js ∧
      js.Sublist roots.val ∧ js.Nodup ∧
      ∀ i ∈ roots.val, ∃ j, Ownership.Entry d.bodies i 0#usize j := by
  obtain ⟨c,make,ok,work⟩ := copy_start g
  obtain ⟨d,h,js,loop,final,subset,once,mapped⟩ :=
    enqueue_bodies false (rest_start roots) ok work read room (by simp)
  refine ⟨c,d,h,js,make,loop,final,subset,once,?_⟩
  intro i mem
  obtain ⟨a,get⟩ := read i mem
  exact mapped i mem a get (.inl rfl)

def nested_bodies (g : graph.Graph) (a : graph.Algorithm) :=
  (a.properties.val.filterMap fun m => g.members.val[m.val]?.map (·.body)) ++
    a.arms.val.map (·.body)

theorem copy_enter {text : Slice materialization.Original}
    {i : graph.Instance} {o : materialization.Original} {a : graph.Algorithm}
    {v u : alloc.vec.Vec graph.Node}
    (ok : CopyState g c) (work : Stack c.work xs)
    (saved : text.val[i.val]? = some o)
    (output : g.rows.val[o.output.val]? = some v)
    (opens : g.rows.val[o.opens.val]? = some u)
    (read : g.bodies.val[i.val]? = some a)
    (members : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p)
    (children : ∀ j ∈ nested_bodies g a, ∃ b, g.bodies.val[j.val]? = some b)
    (room : g.bodies.val.length + a.properties.val.length + a.arms.val.length ≤ Usize.max)
    (space : xs.length + 1 + v.val.length + u.val.length + (nested_bodies g a).length ≤ Usize.max) :
    ∃ d h js, Copies.enter c g text i = .ok (d,h) ∧
      Enqueued g c h d (u.val.map materialization.copy.Task.Visit ++
          v.val.map materialization.copy.Task.Visit ++ .Close i :: xs) js ∧
      js.Sublist (nested_bodies g a) ∧ js.Nodup ∧
      ∀ j ∈ nested_bodies g a, ∀ b, g.bodies.val[j.val]? = some b → b.module = none →
        ∃ k, Ownership.Entry d.bodies j 0#usize k := by
  obtain ⟨w,it,stack,tail,run⟩ :=
    enter_children saved output opens work (by omega) read members (by omega)
  have short : g.bodies.val.length + (nested_bodies g a).length ≤ Usize.max := by
    rw [nested_bodies,List.length_append,List.length_map]
    have := List.length_filterMap_le (fun m => g.members.val[m.val]?.map (·.body)) a.properties.val
    omega
  have tasks : (u.val.map materialization.copy.Task.Visit ++
          v.val.map materialization.copy.Task.Visit ++ .Close i :: xs).length +
          (nested_bodies g a).length ≤ Usize.max := by
    simp only [List.length_append,List.length_map,List.length_cons]
    omega
  have ready : CopyState g {c with work := w} :=
    ⟨⟨ok.nodes,ok.bodies,ok.unique,ok.pairs⟩,ok.small,ok.targets⟩
  obtain ⟨d,h,js,loop,final,subset,once,mapped⟩ :=
    enqueue_bodies true tail ready stack children short tasks
  refine ⟨d,h,js,run.trans loop,?_,subset,once,fun j m b get localBody =>
    mapped j m b get (.inr localBody)⟩
  exact ⟨final.ok,final.frame,final.table,final.prefixBefore,final.size,
    final.pending,final.old,final.fresh⟩

end RustM4.Clauses
