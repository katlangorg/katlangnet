import Proofs.M4.DiscoverSuffix

/-! Each assignment target adds a private helper and a projection. The
holder is already present. Account for the new records by physical address,
so targets with the same spelling still contribute separate occurrences. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering

namespace SourceProjectionJobs

def Extras (g h z : graph.Graph) (ms : List graph.Member) : Prop :=
  ∃ rs : List Record, (∀ x ∈ rs, Written z x) ∧ Balance rs (ms.map (propJob z)) ∧
    (rs.map Record.head).Nodup ∧
    ∀ j ∈ rs.map Record.head, Since g j ∧ ¬ Since h j

end SourceProjectionJobs

namespace SourceProjectionJobs

open RustM2 Host.Registration

variable {g u h z : graph.Graph} {owner : graph.Instance}

private def Later (g h z : graph.Graph) : Prop :=
  ∀ (j : graph.Instance) q, g.bodies.val.length ≤ j.val →
    h.bodies.val[j.val]? = some q →
      ∃ w, z.bodies.val[j.val]? = some w ∧ w.opens = q.opens ∧ w.output = q.output ∧
        w.properties = q.properties ∧ w.kind = q.kind

-- Later iterations change the old owner, but leave every body above it intact.
private def Pass (g h : graph.Graph) (owner : graph.Instance) : Prop :=
  ∀ a, g.bodies.val[owner.val]? = some a →
    ∃ b ms, h.bodies.val[owner.val]? = some b ∧
      b.properties.val = a.properties.val ++ ms ∧
      Keeps g.nodes.val h.nodes.val ∧ Keeps g.rows.val h.rows.val ∧
      Keeps g.members.val h.members.val ∧
      (∀ (j : graph.Instance) q, owner.val < j.val →
        g.bodies.val[j.val]? = some q → h.bodies.val[j.val]? = some q) ∧
      (∀ j, Since h j → Since g j) ∧
      ∀ z, Keeps h.nodes.val z.nodes.val → Keeps h.rows.val z.rows.val →
        Keeps h.members.val z.members.val → Later g h z →
        Ownership.containsRows z 0#usize [] → Extras g h z ms

private theorem join {ms ns : List graph.Member}
    (first : Extras g u z ms) (rest : Extras u h z ns)
    (left : ∀ j, Since u j → Since g j) (right : ∀ j, Since h j → Since u j) :
    Extras g h z (ms ++ ns) := by
  obtain ⟨rs,wr,br,dr,ir⟩ := first
  obtain ⟨ss,ws,bs,ds,is⟩ := rest
  refine ⟨rs ++ ss,?_,?_,?_,?_⟩
  · intro x mem
    exact (List.mem_append.mp mem).elim (wr x) (ws x)
  · unfold Balance at *
    rw [List.map_append,List.map_append,List.flatMap_append]
    refine (br.append bs).trans ?_
    simp only [List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨dr,ds,?_⟩
    rintro j a _ b rfl
    exact (ir j a).2 (is j b).1
  · rw [List.map_append]
    intro j mem
    rcases List.mem_append.mp mem with a|b
    · exact ⟨(ir j a).1,fun fresh => (ir j a).2 (right j fresh)⟩
    exact ⟨left j (is j b).1,(is j b).2⟩

private theorem Pass.trans (first : Pass g u owner) (rest : Pass u h owner) :
    Pass g h owner := by
  intro a read
  obtain ⟨b,ms,atB,one,n₁,r₁,m₁,keep₁,left,front⟩ := first a read
  obtain ⟨c,ns,atC,two,n₂,r₂,m₂,keep₂,right,tail⟩ := rest b atB
  refine ⟨c,ms ++ ns,atC,by rw [two,one,List.append_assoc],n₁.trans n₂,r₁.trans r₂,
    m₁.trans m₂,fun j q lt hit => keep₂ j q lt (keep₁ j q lt hit),
    fun j hit => left j (right j hit),?_⟩
  intro z nodes rows members later empty
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  have old : Later g u z := fun j q low hit =>
    later j q low (keep₂ j q (inside.trans_le low) hit)
  have new : Later u h z := fun j q low hit => later j q (left (.body j) low) hit
  exact join (front z (n₂.trans nodes) (r₂.trans rows) (m₂.trans members) old empty)
    (tail z nodes rows members new empty) left right

private theorem same (b : h.bodies = g.bodies) (n : h.nodes = g.nodes)
    (r : h.rows = g.rows) (m : h.members = g.members) : Pass g h owner := by
  intro a read
  refine ⟨a,[],by rwa [b],by simp,by rw [n];exact .refl _,by rw [r];exact .refl _,
    by rw [m];exact .refl _,fun _ _ _ hit => by rwa [b],?_,?_⟩
  · intro j
    cases j <;> simp [Since,b,n]
  · intro z _ _ _ _ _
    exact ⟨[],by simp,.refl _,by simp,by simp⟩

-- The two signatures and the capture list touch only patterns and names.
private theorem captures {r : lower.Region} {t : Slice U16} {it : Iter raw.Pattern}
    {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r t g ps = .ok (h,out)) : Pass g h owner := by
  induction xs generalizing it g ps with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective call)
    exact same rfl rfl rfl rfl
  | cons p tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    have start : Pass g {g with names} owner := same rfl rfl rfl rfl
    exact start.trans (ih more call)

private theorem signature {xs i} (call : graph.Graph.signature g xs = .ok (i,h)) :
    Pass g h owner := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact same rfl rfl rfl rfl

private theorem prepare {r : lower.Region} {t v i}
    (call : r.unpack v t g = .ok (i,h)) : Pass g h owner := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,loop,call⟩ := returned call
  obtain ⟨⟨_,_⟩,inner,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (captures (rest_start _) loop).trans ((signature inner).trans (signature call))

private theorem bodyRecord {i : graph.Instance} {a : graph.Algorithm} {n : graph.Node}
    (later : Later g h z) (fresh : g.bodies.val.length ≤ i.val)
    (read : h.bodies.val[i.val]? = some a)
    (opens : a.opens = 0#usize) (props : a.properties.val = []) (kind : a.kind ≠ .Family)
    (empty : Ownership.containsRows z 0#usize [])
    (one : Ownership.containsRows z a.output [n]) :
    Written z ⟨.body i,[.row n],1⟩ := by
  obtain ⟨w,hit,o,out,ms,k⟩ := later i a fresh read
  obtain ⟨_,zero,nil⟩ := empty
  change z.rows.val[0]? = some _ at zero
  obtain ⟨_,get,single⟩ := one
  have eq : contents z w = [.row n] := by
    unfold contents
    rw [o,opens,k]
    split
    · contradiction
    simp [rowJobs,zero,nil,ms,props,out,get,single]
  rw [← eq]
  exact .body hit

-- In this order the heads are exactly the root followed by the children
-- of each record. A block points directly to its helper body.
private theorem records {m : graph.Member} {projection helper : graph.Instance}
    {value callee arg call : graph.Node} {word holder : graph.Name} {args : graph.Rows}
    (root : propJob z m = .body projection)
    (wrapper : Written z ⟨.body projection,[.row call],1⟩)
    (binding : Written z ⟨.body helper,[.row value],1⟩)
    (read : z.nodes.val[value.val]? = some ⟨.Read word,none,none⟩)
    (block : z.nodes.val[callee.val]? = some ⟨.Block helper,none,none⟩)
    (input : z.nodes.val[arg.val]? = some ⟨.Read holder,none,none⟩)
    (invoke : z.nodes.val[call.val]? = some ⟨.Call callee args,none,none⟩)
    (one : Ownership.containsRows z args [arg])
    (hi : helper.val = g.bodies.val.length) (pi : projection.val = g.bodies.val.length + 1)
    (vi : value.val = g.nodes.val.length) (ci : callee.val = g.nodes.val.length + 1)
    (ai : arg.val = g.nodes.val.length + 2) (ki : call.val = g.nodes.val.length + 3)
    (bodies : h.bodies.val.length = g.bodies.val.length + 2)
    (nodes : h.nodes.val.length = g.nodes.val.length + 4) : Extras g h z [m] := by
  let es := Ownership.tagged .Callee callee :: Ownership.arguments [arg]
  have order : Ownership.children z (.Call callee args) = some es := by
    obtain ⟨_,get,single⟩ := one
    simp [Ownership.children,get,single,es]
  let rs : List Record := [
    ⟨.body projection,[.row call],1⟩,expression call es (.Call callee args),
    expression callee [] (.Block helper),expression arg [] (.Read holder),
    ⟨.body helper,[.row value],1⟩,expression value [] (.Read word)]
  have heads : rs.map Record.head =
      [.body projection,.row call,.row callee,.row arg,.body helper,.row value] := rfl
  refine ⟨rs,?_,?_,?_,?_⟩
  · intro x mem
    simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact wrapper
    · exact .row invoke order
    · exact .row block rfl
    · exact .row input rfl
    · exact binding
    · exact .row read rfl
  · unfold Balance
    rw [List.map_singleton,root]
    exact .refl _
  · rw [heads]
    simp [List.nodup_cons,hi,pi,vi,ci,ai,ki]
  · rw [heads]
    simp [Since,hi,pi,vi,ci,ai,ki,bodies,nodes]

private theorem carry {id : graph.Rows} {xs : List graph.Node}
    (rows : Keeps g.rows.val h.rows.val) (one : Ownership.containsRows g id xs) :
    Ownership.containsRows h id xs := by
  obtain ⟨v,read,eq⟩ := one
  exact ⟨v,rows _ _ read,eq⟩

private theorem publication {p : graph.Property} {m : graph.Member} {a : graph.Algorithm}
    (read : u.bodies.val[p.owner.val]? = some a)
    (call : graph.Graph.declare u p = .ok (m,h)) : Declares u h p m a := by
  unfold graph.Graph.declare at call
  obtain ⟨v,add,call⟩ := returned call
  let t := {u with members := v}
  have before : t.bodies.val[p.owner.val]? = some a := read
  rw [edit before,bind_ok] at call
  obtain ⟨w,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  let b := {a with properties := w}
  exact ⟨rfl,Host.pushedAny add,⟨w,put_self before b,Host.pushedAny push⟩,
    fun j ne => put_other t ne b,put_length t p.owner b,rfl⟩

private theorem offset {α : Type} {xs ys zs : List α} {i k : Nat} {x : α}
    (eq : ys = xs ++ zs) (pos : i = xs.length + k) (get : zs[k]? = some x) :
    ys[i]? = some x := by
  rw [eq,pos,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact get

-- Immediately before publication both edits are complete. The only
-- subsequent body write is to the owner, strictly below both new slots.
private theorem publish {p : graph.Property} {m : graph.Member} {helper : graph.Instance}
    {binding wrapper : graph.Algorithm} {value callee arg call : graph.Node}
    {word holder : graph.Name} {args : graph.Rows}
    (stored : graph.Graph.declare u p = .ok (m,h))
    (ms : u.members = g.members) (rs : Keeps g.rows.val u.rows.val)
    (bs : u.bodies.val = g.bodies.val ++ [binding,wrapper])
    (ns : u.nodes.val = g.nodes.val ++ [⟨.Read word,none,none⟩,⟨.Block helper,none,none⟩,
      ⟨.Read holder,none,none⟩,⟨.Call callee args,none,none⟩])
    (hi : helper.val = g.bodies.val.length) (pi : p.body.val = g.bodies.val.length + 1)
    (vi : value.val = g.nodes.val.length) (ci : callee.val = g.nodes.val.length + 1)
    (ai : arg.val = g.nodes.val.length + 2) (ki : call.val = g.nodes.val.length + 3)
    (helperFields : binding.opens = 0#usize ∧ binding.properties.val = [] ∧ binding.kind = .Written)
    (projectionFields : wrapper.opens = 0#usize ∧ wrapper.properties.val = [] ∧
      wrapper.kind = .Inferred)
    (output : Ownership.containsRows u binding.output [value])
    (supply : Ownership.containsRows u args [arg])
    (result : Ownership.containsRows u wrapper.output [call]) : Pass g h p.owner := by
  intro a read
  have old := Keeps.append _ bs
  have d := publication (old _ _ read) stored
  have nodes : h.nodes = u.nodes := by rw [d.frame]
  have rows : h.rows = u.rows := by rw [d.frame]
  have added := (congrArg (·.val) nodes).trans ns
  have bl : h.bodies.val.length = g.bodies.val.length + 2 := by simp [d.length,bs]
  have nl : h.nodes.val.length = g.nodes.val.length + 4 := by simp [added]
  have above (j : graph.Instance) (lt : p.owner.val < j.val) :
      h.bodies.val[j.val]? = u.bodies.val[j.val]? :=
    d.other j (fun eq => Nat.ne_of_lt lt (congrArg UScalar.val eq.symm))
  obtain ⟨v,atOwner,append⟩ := d.owner
  refine ⟨_,[m],atOwner,append,Keeps.append _ added,by rwa [rows],
    by rw [← ms];exact Keeps.append _ d.members,
    fun j _ lt hit => (above j lt).trans (old _ _ hit),?_,?_⟩
  · intro j
    cases j <;> simp only [Since,bl,nl] <;> omega
  intro z keepN keepR keepM later empty
  rw [rows] at keepR
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  have atH := (above helper (by omega)).trans (offset (k := 0) bs hi rfl)
  have atP := (above p.body (by omega)).trans (offset bs pi rfl)
  have atM := keepM _ _ (offset (k := 0) d.members d.key rfl)
  obtain ⟨ho,hp,hk⟩ := helperFields
  obtain ⟨po,pp,pk⟩ := projectionFields
  exact records (m := m) (projection := p.body) (word := word) (holder := holder)
    (by simp [propJob,atM])
    (bodyRecord later (by omega) atP po pp (by simp [pk]) empty (carry keepR result))
    (bodyRecord later hi.ge atH ho hp (by simp [hk]) empty (carry keepR output))
    (keepN _ _ (offset (k := 0) added vi rfl)) (keepN _ _ (offset added ci rfl))
    (keepN _ _ (offset added ai rfl)) (keepN _ _ (offset added ki rfl))
    (carry keepR supply) hi pi vi ci ai ki bl nl

private theorem reserve {i k} (call : graph.Graph.slot g k = .ok (i,h)) :
    Last h g.bodies.val i (unused g.next_identity k) ∧ h.nodes = g.nodes ∧
      h.rows = g.rows ∧ h.members = g.members := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨⟨rfl,Host.pushedAny push⟩,rfl,rfl,rfl⟩

private theorem emit {n t} (call : graph.Graph.expression g t none = .ok (n,h)) :
    n.val = g.nodes.val.length ∧ h.nodes.val = g.nodes.val ++ [⟨t,none,none⟩] ∧
      h.bodies = g.bodies ∧ h.rows = g.rows ∧ h.members = g.members := by
  unfold graph.Graph.expression at call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨rfl,Host.pushedAny push,rfl,rfl,rfl⟩

private theorem singleton {r n} (call : graph.Graph.single g n = .ok (r,h)) :
    Ownership.containsRows h r [n] ∧ Keeps g.rows.val h.rows.val ∧
      h.bodies = g.bodies ∧ h.nodes = g.nodes ∧ h.members = g.members := by
  unfold graph.Graph.single at call
  obtain ⟨xs,one,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have add := Host.pushedAny push
  exact ⟨⟨xs,offset (k := 0) add rfl rfl,Host.pushedAny one⟩,
    Keeps.append _ add,rfl,rfl,rfl⟩

private theorem fill {i a b back old} (last : Last g old i a) (same : h.bodies = g.bodies)
    (call : graph.Graph.edit h i = .ok (b,back)) :
    b = a ∧ ∀ x, (back x).bodies.val = old ++ [x] ∧ (back x).nodes = h.nodes ∧
      (back x).rows = h.rows ∧ (back x).members = h.members := by
  have here : Last h old i a := ⟨last.id,by rw [same,last.sto]⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans (edit here.get)))
  exact ⟨rfl,fun x => ⟨(here.put x).sto,rfl,rfl,rfl⟩⟩

set_option maxHeartbeats 680000 in
private theorem projections {r : lower.Region} {src : graph.Property} {t : Slice U16}
    {sigId : graph.Patterns} {it : Cursor raw.Pattern} {xs}
    (rest : Rest it.iter xs) (bound : it.count.val + xs.length ≤ Usize.max)
    (run : lower.Region.assignment_loop it r owner src t g sigId = .ok h) :
    Pass g h owner := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at run
    cases Result.ok_injective run
    exact same rfl rfl rfl rfl
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at run
    cases p <;> try solve | simp at run
    obtain ⟨⟨word,names⟩,_,run⟩ := returned run
    obtain ⟨⟨helper,_⟩,slotH,run⟩ := returned run
    obtain ⟨⟨value,_⟩,read,run⟩ := returned run
    obtain ⟨⟨output,_⟩,bundle,run⟩ := returned run
    obtain ⟨⟨binding,backH⟩,editH,run⟩ := returned run
    obtain ⟨⟨projection,_⟩,slotP,run⟩ := returned run
    obtain ⟨⟨callee,_⟩,block,run⟩ := returned run
    obtain ⟨⟨arg,_⟩,input,run⟩ := returned run
    obtain ⟨⟨args,_⟩,supply,run⟩ := returned run
    obtain ⟨⟨call,_⟩,invoke,run⟩ := returned run
    obtain ⟨⟨rows,_⟩,result,run⟩ := returned run
    obtain ⟨⟨wrapper,backP⟩,editP,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,u⟩,stored,run⟩ := returned run
    rw [List.length_cons] at bound
    refine Pass.trans (u := u) ?_ (ih more (by omega) run)
    -- Subscripts follow the successive arena states in assignment_loop.
    obtain ⟨first,n₁,r₁,m₁⟩ := reserve slotH
    obtain ⟨vi,n₂,b₂,r₂,m₂⟩ := emit read
    obtain ⟨outH,r₃,b₃,n₃,m₃⟩ := singleton bundle
    obtain ⟨headH,updateH⟩ := fill first (b₃.trans b₂) editH
    let x := {binding with parameters := sigId, output, assignment := some (.Helper sigId it.count)}
    obtain ⟨b₄,n₄,r₄,m₄⟩ := updateH x
    obtain ⟨second,n₅,r₅,m₅⟩ := reserve slotP
    obtain ⟨ci,n₆,b₆,r₆,m₆⟩ := emit block
    obtain ⟨ai,n₇,b₇,r₇,m₇⟩ := emit input
    obtain ⟨sup,r₈,b₈,n₈,m₈⟩ := singleton supply
    obtain ⟨ki,n₉,b₉,r₉,m₉⟩ := emit invoke
    obtain ⟨outP,r₁₀,b₁₀,n₁₀,m₁₀⟩ := singleton result
    obtain ⟨headP,updateP⟩ := fill second (b₁₀.trans (b₉.trans (b₈.trans (b₇.trans b₆)))) editP
    let y := {wrapper with output := rows, assignment := some (.Projection src.body it.count)}
    obtain ⟨b₁₁,n₁₁,r₁₁,m₁₁⟩ := updateP y
    rw [r₉] at r₁₀
    rw [r₇,r₆,r₅,r₄] at r₈
    rw [r₂,r₁] at r₃
    have oldRows : Keeps g.rows.val (backP y).rows.val := by
      rw [r₁₁]
      exact r₃.trans (r₈.trans r₁₀)
    rw [n₁] at vi n₂
    rw [n₅,n₄,n₃,n₂] at ci n₆
    rw [n₆] at ai n₇
    rw [n₈,n₇] at ki n₉
    have atP := second.id
    rw [b₄] at atP
    refine publish (g := g) (binding := x) (wrapper := y) (word := word) (holder := src.name)
      (helper := helper) (callee := callee) (args := args) (arg := arg)
      (value := value) (call := call) stored ?_ oldRows ?_ ?_
      first.id (by simpa using atP) vi (by simpa using ci) (by simpa using ai) (by simpa using ki)
      (by simp [x,headH,unused]) (by simp [y,headP,unused]) ?_ ?_ ?_
    · rw [m₁₁,m₁₀,m₉,m₈,m₇,m₆,m₅,m₄,m₃,m₂,m₁]
    · rw [b₁₁,b₄]
      simp
    · rw [n₁₁,n₁₀,n₉]
      simp
    · exact carry (by rw [r₁₁];exact r₈.trans r₁₀) outH
    · exact carry (by rw [r₁₁];exact r₁₀) sup
    · exact carry (by rw [r₁₁];exact .refl _) outP

end SourceProjectionJobs

open SourceProjectionJobs in
theorem source_projection_jobs {r : lower.Region} {owner : graph.Instance} {p : graph.Property}
    {v : Slice raw.Pattern} {t : Slice U16} {g h : graph.Graph} {a : graph.Algorithm}
    (empty : Ownership.containsRows g 0#usize [])
    (read : g.bodies.val[owner.val]? = some a)
    (call : lower.Region.assignment r owner p v t g = .ok h) :
    ∃ b ms, h.bodies.val[owner.val]? = some b ∧
      b.properties.val = a.properties.val ++ ms ∧
      ∀ z : graph.Graph, Keeps h.nodes.val z.nodes.val →
        Keeps h.rows.val z.rows.val → Keeps h.members.val z.members.val →
        (∀ (j : graph.Instance) q, g.bodies.val.length ≤ j.val →
          h.bodies.val[j.val]? = some q →
            ∃ w, z.bodies.val[j.val]? = some w ∧ w.opens = q.opens ∧ w.output = q.output ∧
              w.properties = q.properties ∧ w.kind = q.kind) →
        SourceProjectionJobs.Extras g h z ms := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,build,call⟩ := returned call
  have step := projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (RustM2.rest_start _) (by simp) call
  obtain ⟨b,ms,atB,append,_,kept,_,_,_,jobs⟩ := ((prepare build).trans step) a read
  exact ⟨b,ms,atB,append,fun z n r m later =>
    jobs z n r m later (carry (kept.trans r) empty)⟩

end RustM4.SourceAdmission
