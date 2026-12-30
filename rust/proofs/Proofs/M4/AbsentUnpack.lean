import Proofs.M4.AbsentAdd

/-! Unpacking a capture list changes only the name and pattern
tables. The helper and projection of each target are counted at their
actual allocation sites. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

variable {h : graph.Graph} {r : lower.Region} {text : Slice U16}

private theorem capture {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out)) : Routed g h 0 0 := by
  induction xs generalizing it ps g with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl _
  | cons p tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact (Routed.names _ names).trans (ih more call)

theorem Growth.unpack {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    Routed g h 0 4 := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact ((capture (rest_start _) read).trans (Growth.signature first)).trans (Growth.signature call)

theorem unpack {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    Frame g h 0 :=
  (Growth.unpack call).toFrame

theorem leaf (g : graph.Graph) (key : graph.Name) : Term g ⟨.Read key,none,none⟩ :=
  ⟨⟨[],rfl,Nat.zero_le _⟩,by simp⟩

theorem block (g : graph.Graph) (id : graph.Instance) : Term g ⟨.Block id,none,none⟩ :=
  ⟨⟨[],rfl,Nat.zero_le _⟩,by simp⟩

theorem invocation {f : graph.Node} {args : graph.Rows} (valid : f.val < g.nodes.val.length)
    (single : ∃ v, g.rows.val[args.val]? = some v ∧ v.val = [n]) :
    Term g ⟨.Call f args,none,none⟩ := by
  obtain ⟨_,get,one⟩ := single
  refine ⟨⟨Ownership.tagged .Callee f :: Ownership.arguments [n],?_,?_⟩,?_⟩
  · simp [Ownership.children,get,one]
  · have := RustM3.Driver.platform
    simp [Ownership.arguments]
    omega
  · simpa using valid

end RustM4.Configured.Absent
