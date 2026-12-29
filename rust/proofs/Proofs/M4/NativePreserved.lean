import Proofs.M4.NativePosition
import Relations.M4.SourceImage

/-! Any later extension preserving the existing program also preserves
the exact coordinates, identities and spelling of its native entries. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel

variable {g h : graph.Graph} {p : prelude.Prelude} {ops : Slice prelude.Operation}

theorem Formal.later {a x} (f : Formal g a x) (words : Words.Embeds g.names h.names) :
    Formal h a x := by
  obtain ⟨i,get,eq⟩ := f
  exact ⟨i,words _ _ get,eq⟩

private theorem liftPairs {α β} {p q : α → β → Prop} {xs ys}
    (pairs : List.Forall₂ p xs ys) (keep : ∀ a b, p a b → q a b) :
    List.Forall₂ q xs ys := by
  induction pairs with
  | nil => exact .nil
  | cons head _ ih => exact .cons (keep _ _ head) ih

theorem Native.later {i kind args ms} (a : Native g i kind args ms)
    (keep : Preserved g h) : Native h i kind args ms := by
  obtain ⟨b,v,entry,mode,parent,unit,assignment,pending,members,opens,out,arms,params,
    incoming,formals,positions⟩ := a
  obtain ⟨_,_,bodies,_,_,patterns,words,_⟩ := keep
  exact ⟨b,v,bodies _ _ entry,mode,parent,unit,assignment,pending,members,opens,out,arms,
    patterns _ _ params,incoming,liftPairs formals (fun _ _ f => f.later words),positions⟩

theorem Declares.later {owner w m id} (d : Declares g owner w m id)
    (keep : Preserved g h) : Declares h owner w m id := by
  obtain ⟨i,get,entry⟩ := d
  exact ⟨i,keep.2.2.2.2.2.2.1 _ _ get,keep.2.1 _ _ entry⟩

theorem Offers.later {owner a ids} (o : Offers g owner a ids) (keep : Preserved g h) :
    Offers h owner a ids := ⟨o.1.later keep,o.2.later keep⟩

theorem Catalogue.later (c : Catalogue g p ops) (keep : Preserved g h) :
    Catalogue h p ops := by
  obtain ⟨str,alg,inv,args,builtins,load,m,pairs,extra,standardAt,directive,math,
    paired,host,top,group,distinct⟩ := c
  have words := keep.2.2.2.2.2.2.1
  refine ⟨words _ _ str,words _ _ alg,words _ _ inv,words _ _ args,builtins,load,m,pairs,extra,
    liftPairs standardAt (fun _ _ a => a.later keep),directive.later keep,math.later keep,
    liftPairs paired ?_,liftPairs host (fun _ _ a => a.later keep),
    top.later keep,group.later keep,distinct⟩
  exact fun _ _ pair => ⟨pair.1.later keep,pair.2.later keep⟩

end RustM4.SourceImage
