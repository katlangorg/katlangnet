import Proofs.M4.GeneratedCall
import Proofs.M4.Sealed

namespace RustM4.Spread

open Aeneas.Std katlang_kernel

theorem insert {g : graph.Graph} {m : overlay.Map} {n : graph.Node} {r : rewrite.Rewrites}
    {e p} (atN : g.nodes.val[n.val]? = some e) (position : m.places.val[n.val]? = some p)
    (paired : g.nodes.val.length = m.places.val.length)
    (room : g.nodes.val.length < Usize.max) (space : r.applications.val.length < Usize.max)
    (id : graph.Instance) (d : signature.seal.Demand) (args : graph.Rows) :
    ∃ k t h u, rewrite.Rewrites.insert_call r g m id d n args = .ok (k,t,h,u) ∧
      Inserted g h m u n e p args k ∧
      t.applications.val = r.applications.val ++ [⟨id,d,k,args,false⟩] ∧
      {t with applications := r.applications} = r := by
  obtain ⟨k,h,u,call,valid⟩ := invoke atN position paired room args
  obtain ⟨v,push,eq⟩ := RustM2.push r.applications ⟨id,d,k,args,false⟩ space
  rw [rewrite.Rewrites.insert_call,call,bind_ok]
  exact ⟨k,{r with applications := v},h,u,by simp [push],valid,eq,rfl⟩

end RustM4.Spread
