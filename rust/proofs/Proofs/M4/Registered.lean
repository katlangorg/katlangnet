import Proofs.M4.Family
import Relations.M4.CoreBridge
import Relations.M4.Reservation

/-! Published members retain their meaning under later declarations.
A pre-existing clause body has already been classified. This is stronger
than just remembering that a handle still indexes an allocated slot. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel

variable {g h k : graph.Graph} {r : lower.Region}

theorem Classified.marked {group} (same : Classified g h) (given : Marked r g group) :
    Marked r h group := by
  intro conditional i mem
  obtain ⟨a,atBody,kind⟩ := given conditional i mem
  obtain ⟨j,rfl⟩ := address ((List.getElem?_eq_some_iff.mp atBody).choose.trans_le g.bodies.property)
  obtain ⟨b,seen,old⟩ := same j a atBody (by simp [kind])
  exact ⟨b,seen,old.kind.trans kind⟩

theorem Arms.classified {group i a} (given : Arms r group i a) : a.kind ≠ .Inferred := by
  have shape := given.2
  cases eq : group.grouping <;> rw [eq] at shape <;> simp [shape.1]

theorem Space.restrict {n j} (s : Space g n) (le : j ≤ n) : Space g j := by
  obtain ⟨_,_,_,_,_,_,_⟩ := s
  constructor <;> omega

structure Prepared (g : graph.Graph) (n : Nat) : Prop where
  indexed : Words.Indexed g.names
  counted : Counted g
  space : Space g n

structure Added (g h : graph.Graph) (i : graph.Instance) (ms : List graph.Member)
    (changed : List Nat) (left : Nat) : Prop where
  after : Prepared h left
  grows : Retains g h
  steady : Unchanged g h changed
  order : Appends g h i ms

theorem Added.refl {n} (s : Prepared g n) (i : graph.Instance) : Added g g i [] [] n :=
  ⟨s,Retains.refl _,Unchanged.refl _,Appends.refl _ _⟩

theorem Added.trans {n k' i ms ns changed later} (p : Added g h i ms changed n)
    (q : Added h k i ns later k') : Added g k i (ms ++ ns) (changed ++ later) k' :=
  ⟨q.after,p.grows.trans q.grows,p.steady.trans q.steady,p.order.trans q.order⟩

theorem Fresh.remaining {xs ys} (p : Fresh g (xs ++ ys)) (q : Unchanged g h xs)
    (disjoint : (xs ++ ys).Nodup) : Fresh h ys := by
  refine p.split.2.later q ?_
  intro n mem old
  exact (List.nodup_append.mp disjoint).2.2 n old n mem rfl

end RustM4.Lowering

namespace RustM4.CoreView

open Aeneas.Std katlang_kernel Lowering

variable {r : lower.Region} {t : Slice U16} {tree : raw.Tree} {g h : graph.Graph}
  {i : graph.Instance}

theorem Direct.later {p m} (old : Direct r t tree g i p m)
    (keep : Retains g h) (same : Classified g h) : Direct r t tree h i p m := by
  cases old with
  | property member word edge =>
    exact .property (keep.members _ _ member) (keep.words _ _ word) edge
  | group lookup start member word body arms marked =>
    obtain ⟨b,read,prior⟩ := same _ _ body arms.classified
    exact .group lookup start (keep.members _ _ member) (keep.words _ _ word)
      read (prior.arms_preserved arms) (same.marked marked)

theorem Target.later {holder packed b m} (old : Target r t g i holder packed b m)
    (keep : Retains g h) (same : Classified g h) : Target r t h i holder packed b m := by
  obtain ⟨n,w,k,a,y,c,f,x,v,args,rs,xs,ys,member,word,wr,row,written,call,block,
    argList,one,arg,helper,kind,params,output,single,value⟩ := old
  obtain ⟨a',wr',p⟩ := keep.bodies w _ wr
  obtain ⟨z,read,q⟩ := keep.bodies k _ helper
  obtain ⟨z',seen,head⟩ := same k _ helper (by simp [kind])
  cases Option.some.inj (read.symm.trans seen)
  refine ⟨n,w,k,a',z,c,f,x,v,args,rs,xs,ys,keep.members _ _ member,keep.words _ _ word,
    wr',?_,written,keep.nodes _ _ call,keep.nodes _ _ block,keep.rows _ _ argList,one,
    keep.nodes _ _ arg,read,head.kind.trans kind,head.parameters.trans params,?_,single,
    keep.nodes _ _ value⟩
  · rw [p.output]
    exact keep.rows _ _ row
  · rw [q.output]
    exact keep.rows _ _ output

theorem Targets.later {holder packed ps ms} (old : Targets r t g i holder packed ps ms)
    (keep : Retains g h) (same : Classified g h) : Targets r t h i holder packed ps ms := by
  induction old with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.later keep same) ih

theorem Unpacked.later {s p b ms} (old : Unpacked r t tree g i s p b ms)
    (keep : Retains g h) (same : Classified g h) : Unpacked r t tree h i s p b ms := by
  obtain ⟨v,m,rest,n,id,packed,lookup,eq,decl,word,edge,all⟩ := old
  exact ⟨v,m,rest,n,id,packed,lookup,eq,keep.members _ _ decl,keep.words _ _ word,edge,
    all.later keep same⟩

theorem Declarations.later {ps ms} (old : Declarations r t tree g i ps ms)
    (keep : Retains g h) (same : Classified g h) : Declarations r t tree h i ps ms := by
  induction old with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.later keep same) ih
  | assignment values _ ih => exact .assignment (values.later keep same) ih

theorem Declarations.join {ps ms qs ns}
    (p : Declarations r t tree g i ps ms) (q : Declarations r t tree g i qs ns) :
    Declarations r t tree g i (ps ++ qs) (ms ++ ns) := by
  induction p with
  | nil => exact q
  | cons first _ ih => exact .cons first ih
  | assignment values _ ih =>
    rw [List.append_assoc]
    exact .assignment values ih

end RustM4.CoreView
