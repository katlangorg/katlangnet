import Proofs.M4.ImportEntries
import Proofs.M4.ResourceLookup
import Proofs.M4.Request

/-! A resource may be reached through several levels of aliases. Its
own canonical spelling still selects that same resource. The loader
copies precisely the UTF-16 sequence that was given to the parser. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel RustM2 modules.acquire

variable {resources : List Resource} {w : List U16} {item : Resource}

private theorem suffix (choose : Selects resources w item) (tail : List Resource) :
    Selects (resources ++ tail) w item := by
  cases choose with
  | here saw first fixed =>
    rw [List.append_assoc,List.cons_append]
    exact .here saw first fixed
  | earlier saw first prior =>
    rw [List.append_assoc,List.cons_append]
    exact .earlier saw first prior

theorem canonical (choose : Selects resources w item) :
    Selects resources item.canonical.val item := by
  induction choose with
  | here _ _ fixed => exact .here (.inl rfl) fixed fixed
  | earlier _ _ _ ih => exact suffix ih _

private theorem copied {it : Iter U16} {xs : List U16} {v : Vec U16} (tail : Rest it xs)
    (room : v.val.length + xs.length ≤ Usize.max) :
    ∃ out, Loader.accept_loop it v = .ok out ∧ out.val = v.val ++ xs := by
  induction xs generalizing it v with
  | nil =>
    rw [Loader.accept_loop,exhausted tail,bind_ok]
    exact ⟨_,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [List.length_cons] at room
    obtain ⟨a,step,placed⟩ := RustM2.push v x (by omega)
    obtain ⟨out,run,eq⟩ := ih (v := a) rest (by rw [placed,List.length_append];simp;omega)
    exact ⟨out,by rw [Loader.accept_loop,get,bind_ok];simp only [uncurry_apply_pair,step,bind_ok,run],
      by simp [eq,placed]⟩

theorem saved (text : Vec U16) :
    Loader.accept_loop ⟨alloc.vec.Vec.deref text,0⟩ (alloc.vec.Vec.new U16) = .ok text := by
  obtain ⟨out,run,eq⟩ := copied (v := alloc.vec.Vec.new U16) (Lowering.iterates text) (by simp)
  have same : out = text := by
    apply alloc.vec.Vec.ext
    simpa using eq
  rwa [same] at run

def received (r : Request) (text : Vec U16) (tree : raw.Document) (site : Option graph.Site) :
    modules.source.Source :=
  ⟨r.target.url,text,tree,r.site,site,none,none,alloc.vec.Vec.new _,0#usize,false,alloc.vec.Vec.new _⟩

theorem parsed_source {g : graph.Graph} {r : Request} {profile cost cap tree site}
    {text : Vec U16}
    (which : Resources.Match g.names resources w r.target)
    (atIndex : resources[r.target.index.val]? = some item)
    (response : item.response = .Source text)
    (nest : Loading.nested profile r (some cost))
    (read : parser.parse (alloc.vec.Vec.deref text) cap cost.profile = .ok tree) :
    Parsed resources g cap profile (received r text tree site) := by
  obtain ⟨q,hit,word,choice⟩ := which
  have eq := Option.some.inj (hit.symm.trans atIndex)
  subst item
  obtain ⟨_,again,spec⟩ := RustM3.source_parser (alloc.vec.Vec.deref text) cap cost.profile
  cases Result.ok_injective (again.symm.trans read)
  refine ⟨_,q,cost.profile,word,canonical choice,rfl,response,?_,read,spec⟩
  cases profile <;> simp only [Loading.nested] at nest
  case Native =>
    obtain ⟨a,eq,kind,_⟩ := nest
    cases Option.some.inj eq
    exact kind
  all_goals
    split at nest
    · contradiction
    obtain ⟨a,k,eq,kind,_⟩ := nest
    cases Option.some.inj eq
    exact ⟨k,kind⟩

end RustM4.SourceImage.Imported
