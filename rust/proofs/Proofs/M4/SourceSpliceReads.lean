import Proofs.M4.SourceLoadSites

/-! A splice replaces either a call or the body of its holder. A pending
literal can share a callee or URL with that call. Its reads survive because
neither of those expressions can itself be the call being replaced. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage SourceBranches

namespace SourceSpliceReads

variable {g h : graph.Graph} {node n : graph.Node} {holder : Option graph.Member}
    {id : graph.Instance} {w : List U16} {m : graph.Member}

private theorem names_eq (write : Replacement g h node holder id) : h.names = g.names := by
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := write <;> rfl

private theorem keep_literal {word : List U16} (site : Literal g node w)
    (write : Replacement g h node holder id) (other : node ≠ n)
    (lit : Literal g n word) : Literal h n word := by
  cases holder with
  | some _ =>
    obtain ⟨_,_,_,rfl,_⟩ := write
    exact lit
  | none =>
    obtain ⟨_,nodes,_,rfl,store⟩ := write
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,here,_⟩ := site
    obtain ⟨f,item,args,callee,url,s,e,a,b,c,d,xs,call,read,load,row,one,str,text⟩ := lit
    have away : node.val ≠ n.val := fun eq => other (UScalar.eq_of_val_eq eq)
    have fn : node.val ≠ f.val := by
      intro eq
      rw [eq] at here
      cases Option.some.inj (here.symm.trans read)
    have arg : node.val ≠ item.val := by
      intro eq
      rw [eq] at here
      cases Option.some.inj (here.symm.trans str)
    refine ⟨f,item,args,callee,url,s,e,a,b,c,d,xs,?_,?_,load,row,one,?_,text⟩
    · change nodes.val[n.val]? = _
      rwa [store,List.getElem?_set_ne away]
    · change nodes.val[f.val]? = _
      rwa [store,List.getElem?_set_ne fn]
    · change nodes.val[item.val]? = _
      rwa [store,List.getElem?_set_ne arg]

private theorem same_node (left : Holds g node m) (right : Holds g n m) : node = n := by
  obtain ⟨_,_,_,_,_,member,body,_,_,_,_,_,_,_,output,one⟩ := left
  obtain ⟨_,_,_,_,_,member',body',_,_,_,_,_,_,_,output',one'⟩ := right
  cases Option.some.inj (member.symm.trans member')
  cases Option.some.inj (body.symm.trans body')
  cases Option.some.inj (output.symm.trans output')
  simpa using one.symm.trans one'

private theorem keep_holder (which : ∀ k, holder = some k → Holds g node k)
    (write : Replacement g h node holder id) (other : node ≠ n)
    (held : Holds g n m) : Holds h n m := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,_⟩ := write
    exact held
  | some k =>
    obtain ⟨_,members,_,rfl,store⟩ := write
    have away : k.val ≠ m.val := by
      intro eq
      cases UScalar.eq_of_val_eq eq
      exact other (same_node (which _ rfl) held)
    obtain ⟨p,a,ps,opens,rows,get,rest⟩ := held
    refine ⟨p,a,ps,opens,rows,?_,rest⟩
    change members.val[m.val]? = some p
    rwa [store,List.getElem?_set_ne away]

private theorem classify (write : Replacement g h node holder id) (held : Holds h n m) :
    Holds g n m ∨ (holder = some m ∧ ∃ a rows, g.bodies.val[id.val]? = some a ∧
      g.rows.val[a.output.val]? = some rows ∧ rows.val = [n]) := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,_⟩ := write
    exact .inl held
  | some k =>
    obtain ⟨_,members,old,rfl,store⟩ := write
    obtain ⟨p,a,ps,opens,rows,get,rest⟩ := held
    change members.val[m.val]? = some p at get
    rw [store] at get
    by_cases same : k.val = m.val
    · cases UScalar.eq_of_val_eq same
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).choose] at get
      cases Option.some.inj get
      obtain ⟨body,_,_,_,_,_,_,_,output,one⟩ := rest
      exact .inr ⟨rfl,a,rows,body,output,one⟩
    rw [List.getElem?_set_ne same] at get
    exact .inl ⟨p,a,ps,opens,rows,get,rest⟩

end SourceSpliceReads

open SourceSpliceReads

/-- Cache hits and completions preserve reads at other sites. Only the
redirected member can gain a new held node, which must be the imported
root's sole output. -/
theorem source_splice_reads {g h : graph.Graph} {node : graph.Node} {holder : Option graph.Member}
    {id : graph.Instance} {w : List U16}
    (which : ∀ m, holder = some m → Holds g node m)
    (site : Literal g node w)
    (write : Replacement g h node holder id) :
    (∀ x : modules.discover.Load, node ≠ x.node → SiteReads g x → SiteReads h x) ∧
    (∀ n : graph.Node, node ≠ n → ∀ rs s, FromLiteral rs g n s → FromLiteral rs h n s) ∧
    (∀ n m, Holds h n m → Holds g n m ∨
      (holder = some m ∧ ∃ a rows, g.bodies.val[id.val]? = some a ∧
        g.rows.val[a.output.val]? = some rows ∧ rows.val = [n])) := by
  refine ⟨?_,?_,fun _ _ => classify write⟩
  · intro x other before
    refine ⟨fun m sel => keep_holder which write other (before.holder m sel),?_⟩
    intro key word fixed spell
    rw [names_eq write] at spell
    exact keep_literal site write other (before.literal key word fixed spell)
  intro n other rs s prior
  obtain ⟨word,r,lit,chosen,spell,source⟩ := prior
  exact ⟨word,r,keep_literal site write other lit,chosen,by rwa [names_eq write],source⟩

end RustM4.SourceAdmission
