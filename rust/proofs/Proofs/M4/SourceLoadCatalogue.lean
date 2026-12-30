import Proofs.M4.ImportDispatch
import Proofs.M4.NativePreserved

/-! A module root is stamped outside the original graph. Edits inside
the graph can mark a branch or redirect an inferred holder. Neither
edit can affect a native body or a declaration naming one. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {g h : graph.Graph} {p : prelude.Prelude} {ops : Slice prelude.Operation}

namespace SourceLoadCatalogue

private theorem tagged_graph {u s root a left} (put : Placed u s g h root a left) :
    Preserved g (Imported.tag h u root a) := by
  obtain ⟨nodes,members,bodies,links,rows,patterns,words,levels⟩ := put.appended.2.2.1
  refine ⟨nodes,members,?_,links,rows,patterns,words,levels⟩
  intro i x read
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  have ne : root.val ≠ i := Nat.ne_of_gt (Nat.lt_of_lt_of_le inside put.fresh)
  simp only [Imported.tag,Lowering.put,RustM3.write_val,List.getElem?_set_ne ne]
  exact bodies i x read

private theorem answer_catalogue {l k n out r room units todo response ids tasks}
    (native : Catalogue g p ops)
    (step : Answer l g n r room units todo response k h out ids tasks) :
    Catalogue h p ops := by
  cases step with
  | cancelled => exact native
  | failed insert _ =>
    exact native.later ⟨Lowering.Keeps.refl _,Lowering.Keeps.refl _,Lowering.Keeps.refl _,
      Lowering.Keeps.refl _,Lowering.Keeps.refl _,Lowering.Keeps.refl _,insert.old,rfl⟩
  | source reply =>
    cases reply with
    | length | aggregate | invalid | deep => exact native
    | entered _ _ _ put _ _ _ _ _ => exact native.later (tagged_graph put)

/-- Only declarations pointing to native bodies need to survive.
For a Math alias the native witness comes from its paired offer. -/
private theorem edited (native : Catalogue g p ops)
    (bodies : alloc.vec.Vec graph.Algorithm) (members : alloc.vec.Vec graph.Property)
    (keepBody : ∀ (i : graph.Instance) a c, g.bodies.val[i.val]? = some a →
      a.kind = .Native c → bodies.val[i.val]? = some a)
    (keepMember : ∀ (m : graph.Member) (x : graph.Property) a c,
      g.members.val[m.val]? = some x → g.bodies.val[x.body.val]? = some a →
      a.kind = .Native c → members.val[m.val]? = some x) :
    Catalogue {g with bodies,members} p ops := by
  let v := {g with bodies,members}
  have body {i c args ms} (n : Native g i c args ms) : Native v i c args ms := by
    obtain ⟨a,ps,read,kind,rest⟩ := n
    exact ⟨a,ps,keepBody i a c read kind,kind,rest⟩
  have decl {owner word m i c args ms} (d : Declares g owner word m i)
      (n : Native g i c args ms) : Declares v owner word m i := by
    obtain ⟨key,spells,entry⟩ := d
    obtain ⟨a,_,read,kind,_⟩ := n
    exact ⟨key,spells,keepMember m _ a c entry read kind⟩
  have offer {owner item pair} (o : Offers g owner item pair) : Offers v owner item pair :=
    ⟨decl o.1 o.2,body o.2⟩
  obtain ⟨str,alg,inv,args,builtins,load,m,pairs,extra,standardAt,directive,math,
    paired,host,top,group,distinct⟩ := native
  refine ⟨str,alg,inv,args,builtins,load,m,pairs,extra,
    standardAt.imp (fun _ _ o => offer o),offer directive,decl math group,
    paired.imp ?_,host.imp (fun _ _ o => offer o),body top,body group,distinct⟩
  exact fun _ _ pair => ⟨offer pair.1,decl pair.2 pair.1.2⟩

end SourceLoadCatalogue

open SourceLoadCatalogue

theorem source_fetch_catalogue {l k : Loader} {n out : reports.Reports}
    {r : Request} {item : SourceImage.Resource}
    {units ids : List graph.Unit} {todo tasks : List Step}
    (native : Catalogue g p ops)
    (step : Fetch l g n r item units todo k h out ids tasks) :
    Catalogue h p ops := by
  cases step with
  | depth | count | nested => exact native
  | request _ _ _ _ answer => exact answer_catalogue native answer

theorem source_pending_catalogue {i : graph.Instance} {a : graph.Algorithm}
    (native : Catalogue g p ops)
    (body : g.bodies.val[i.val]? = some a) (branch : a.kind = .Branch)
    (mark : Marked g h i none) :
    Catalogue h p ops := by
  obtain ⟨_,bodies,_,rfl,set⟩ := mark
  refine edited native bodies g.members ?_ (fun _ _ _ _ read _ _ => read)
  intro j b c read kind
  have ne : i.val ≠ j.val := by
    intro eq
    rw [←eq] at read
    cases Option.some.inj (body.symm.trans read)
    rw [branch] at kind
    contradiction
  rw [set,List.getElem?_set_ne ne]
  exact read

theorem source_splice_catalogue {node : graph.Node} {holder : Option graph.Member}
    {id : graph.Instance} (native : Catalogue g p ops)
    (found : ∀ m, holder = some m → Holds g node m)
    (edit : Replacement g h node holder id) :
    Catalogue h p ops := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact native
  | some m =>
    obtain ⟨_,members,_,rfl,set⟩ := edit
    obtain ⟨_,_,_,_,_,atMember,atBody,inferred,_⟩ := found m rfl
    refine edited native g.bodies members (fun _ _ _ read _ => read) ?_
    intro j x a c read entry kind
    have ne : m.val ≠ j.val := by
      intro eq
      rw [←eq] at read
      cases Option.some.inj (atMember.symm.trans read)
      cases Option.some.inj (atBody.symm.trans entry)
      rw [inferred] at kind
      contradiction
    rw [set,List.getElem?_set_ne ne]
    exact read

end RustM4.SourceAdmission
