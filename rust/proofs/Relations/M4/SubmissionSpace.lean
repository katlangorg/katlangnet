import Relations.M4.SubmissionRecord
import Relations.M4.WrittenLabels

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel

/-- Count a declaration's key fields together with its actual captured
names and owner annotations. A parent level has the same format as a body. -/
def keyWidth (p : host.Declaration) : Nat :=
  6 + (Written.Keys.metadata (some p.access)).length

def FitsLevel (l : host.Level) : Prop :=
  (l.declarations.val.map keyWidth).sum ≤ Usize.max

def FitsRequest : Request → Prop
  | .algorithm a => FitsLevel a.scope
  | .level l | .named l _ => FitsLevel l
  | _ => True

def FitsKeys (qs : List Request) : Prop := ∀ q ∈ qs, FitsRequest q

/-- Registration may append many access records. Old handles always
select the submitted declaration's access, independently of this suffix. -/
def widthAt (xs : List host.Access) (i : graph.Member) : Nat :=
  6 + (Written.Keys.metadata xs[i.val]?).length

structure Arranged (g : graph.Graph) (xs : List host.Access) : Prop where
  aligned : g.members.val.length = xs.length
  space : ∀ tail, ∀ b ∈ g.bodies.val, (b.properties.val.map (widthAt (xs ++ tail))).sum ≤ Usize.max

end RustM4.Host.Input
