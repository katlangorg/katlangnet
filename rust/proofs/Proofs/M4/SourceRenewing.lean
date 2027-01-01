import Proofs.M4.SourceRenewingRoom
import Proofs.M4.SourceRenewingBuild
import Proofs.M4.SourceRenewingTables
import Proofs.M4.SourceRenewingWalks
import Proofs.M4.SourceRenewingForward
import Proofs.M4.SourceRenewingCalls
import Proofs.M4.SourceRenewingOccur
import Proofs.M4.SourceRenewingBodies
import Proofs.M4.SourceRenewingAlias
import Proofs.M4.SourceRenewingPrepared
import Proofs.M4.SourceRenewingRewritten

/-! The planned rewrite of an admitted program, on 32 and on 64 bits.

Each occurrence pays at its end for the expressions and the rows that it added. So while the meter is
clean, the storage limit bounds the whole program. The first charge that fails ends the pass, and the
one occurrence that stays unpaid fits into the address space, because the rewrite walks short lists
only. The pass therefore returns for every meter. -/
