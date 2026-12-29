import Proofs.M4.FlagLoad
import Proofs.M4.NativePreserved

/-! Native functions, Math and the prelude owner have no open or output
rows anywhere in their member trees. The scan therefore never flags
one of their bodies. Both vectors of every signature are preserved. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel

variable {g h : graph.Graph} {s : modules.source.Modules} {p : prelude.Prelude}
    {ops : Slice prelude.Operation}

private def RowlessMember (g : graph.Graph) (m : graph.Member) : Prop :=
  ∀ a, g.members.val[m.val]? = some a → Rowless g a.body

private theorem quietChild {owner word m id} (known : Declares g owner word m id)
    (blank : Rowless g id) : RowlessMember g m := by
  obtain ⟨_,_,stored⟩ := known
  intro a found
  cases Option.some.inj (stored.symm.trans found)
  exact blank

theorem Native.rowless {id k args ms} (native : Native g id k args ms)
    (children : ∀ (m : graph.Member) a, m ∈ ms → g.members.val[m.val]? = some a →
      Rowless g a.body) : Rowless g id := by
  obtain ⟨a,_,get,kind,_,_,_,_,members,opens,output,_⟩ := native
  exact .make get (by simp [kind]) opens output (by rw [members];exact children)

private theorem plainBody {id k args} (native : Native g id k args []) :
    Rowless g id := native.rowless (by simp)

private theorem allOffers {owner es pairs} (items : List.Forall₂ (Offers g owner) es pairs) :
    ∀ x ∈ pairs.map Prod.fst, RowlessMember g x := by
  induction items with
  | nil => simp
  | cons off _ ih =>
    intro x hit
    rcases List.mem_cons.mp hit with rfl | later
    · exact quietChild off.1 (plainBody off.2)
    exact ih x later

private theorem mathOffers {pairs} (items : List.Forall₂ (Paired g p) functions pairs) :
    (∀ x ∈ pairs.map Prod.fst, RowlessMember g x) ∧
    (∀ x ∈ pairs.map (·.2.1), RowlessMember g x) := by
  generalize functions = fs at items
  induction items with
  | nil => simp
  | cons pair _ ih =>
    have empty := plainBody pair.1.2
    constructor
    · intro x hit
      rcases List.mem_cons.mp hit with rfl | later
      · exact quietChild pair.1.1 empty
      exact ih.1 _ later
    · intro x hit
      rcases List.mem_cons.mp hit with rfl | later
      · exact quietChild pair.2 empty
      exact ih.2 _ later

theorem Catalogue.rowless (cat : Catalogue g p ops) :
    Rowless g p.owner ∧ Rowless g p.math := by
  obtain ⟨_,_,_,_,builtins,directive,m,pairs,extra,standardAt,load,mathAt,paired,
    supplied,top,math,_⟩ := cat
  obtain ⟨names,aliases⟩ := mathOffers paired
  have group := math.rowless (fun x a hit => names x hit a)
  refine ⟨top.rowless ?_,group⟩
  intro x a hit
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with ((built | (rfl | rfl)) | pair) | also
  · exact allOffers standardAt _ built a
  · exact quietChild load.1 (plainBody load.2) a
  · exact quietChild mathAt group a
  · exact aliases _ pair a
  · exact allOffers supplied _ also a

theorem Unfetched.native_body {i k args ms} (walk : Unfetched g s h) (safe : Rowless g i)
    (native : Native g i k args ms) : Native h i k args ms := by
  obtain ⟨_,embed,_,steps⟩ := walk.flags
  obtain ⟨names,_,pats,_,unchanged⟩ := steps.fields
  have avoid : ∀ x ∈ s.deferred.val, x.body ≠ i := by
    rintro x mem rfl
    exact walk.clauses x mem safe
  obtain ⟨a,v,entry,kind,parent,unit,assignment,pending,members,opens,out,arms,params,
    incoming,formals,positions⟩ := native
  refine ⟨a,v,by rw [unchanged i avoid];exact entry,kind,parent,unit,assignment,pending,
    members,opens,out,arms,by rw [pats];exact params,incoming,?_,positions⟩
  have more : Words.Embeds g.names h.names := by rw [names];exact embed
  exact formals.imp (fun _ _ f => f.later more)

private theorem moved {owner word m id} (walk : Unfetched g s h)
    (original : Declares g owner word m id) : Declares h owner word m id := by
  obtain ⟨_,embed,_,steps⟩ := walk.flags
  obtain ⟨names,members,_⟩ := steps.fields
  obtain ⟨i,get,entry⟩ := original
  exact ⟨i,by rw [names];exact embed _ _ get,by rw [members];exact entry⟩

private theorem offered {owner item ids} (walk : Unfetched g s h)
    (original : Offers g owner item ids) : Offers h owner item ids :=
  ⟨moved walk original.1,walk.native_body (plainBody original.2) original.2⟩

theorem Unfetched.natives (walk : Unfetched g s h) (native : Catalogue g p ops) :
    Catalogue h p ops := by
  obtain ⟨base,group⟩ := native.rowless
  obtain ⟨_,embed,_,steps⟩ := walk.flags
  have words : Words.Embeds g.names h.names := by rw [steps.fields.1];exact embed
  obtain ⟨str,alg,inv,args,builtins,load,m,pairs,extra,standardAt,directive,math,
    paired,host,top,namespaceBody,distinct⟩ := native
  refine ⟨words _ _ str,words _ _ alg,words _ _ inv,words _ _ args,builtins,load,m,pairs,extra,
    standardAt.imp (fun _ _ a => offered walk a),offered walk directive,moved walk math,
    paired.imp ?_,host.imp (fun _ _ a => offered walk a),walk.native_body base top,
    walk.native_body group namespaceBody,distinct⟩
  exact fun _ _ pair => ⟨offered walk pair.1,moved walk pair.2⟩

end RustM4.SourceImage
