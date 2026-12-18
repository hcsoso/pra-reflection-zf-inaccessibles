import TimeTravelZF.BoundaryTableTicket
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid Travel.Agreement
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Cert.Vault.Special
open Vault.Correspondence (agreement)
open Exit Reindex Lowering Placement Funding Annotation
open Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth (recordAt sourceTable)
variable {n : Nat} {Δ : List (Formula n)}
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
variable {log table ctx xs ann refs ms tag : Term n}

open Track.Batch (terms)
def condition (N p s log y q tag x t r m f w g : Term n) :=
  Formula.imp (.eq tag (.numeral 8)) (caller N p s log f x t r w m g y q)

def pattern : Formula 14 := condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13)

set_option maxHeartbeats 2000000 in
theorem freePattern : QuantifierFree pattern := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem instantiate (N p s log y q tag x t r m f w g : Term n) :
    pattern.subst (terms N p s log y q tag x t r m f w g) = condition N p s log y q tag x t r m f w g := by
  simp only [pattern,terms,condition,caller,holds,ticket,useAt,Mixed.payload,
    Travel.denial,Env.frozen,Mixed.frameFor,dest,Exit.branch,nonzeroTerm,Formula.neg,
    Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.recordAt,Denials.live,Denials.held,Travel.slot,part,tailAt,
    Placement.entries,drop,cat,Internal.lower,required,cost,Funding.reserve,Travel.plus,depth,demand,summary,Travel.width,dots,
    same,graph,stamp,credit,history,snoc,pointsTo,Links.number,sourceF,Links.context,notes,children,site,
    fixedPart,Links.record,Links.target,Inputs.Archive.Ledger.entry,Annotation.page,Annotation.deps,Annotation.frame,
    Annotation.left,Annotation.pivot,counter,origin,keyData,markData,keyDot,markDot,compatible,
    Links.shape,Denials.rank,ObjectWalk.Mixed.ready,ObjectWalk.Mixed.onNote,ObjectWalk.Mixed.exactRows,
    Rows.pending,Rows.positions,Rows.selects,Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,Env.obj,Env.nums,
    Vault.Correspondence.agreement,Library.Partial.Walk.code,ObjectWalk.Joint.valid,
    ObjectWalk.Joint.inScope,ObjectWalk.Joint.probe,ObjectWalk.Joint.edges,ObjectWalk.Joint.dots2,
    ObjectWalk.Joint.mask,mapped,ObjectWalk.compare,ObjectWalk.check,ObjectWalk.world,ObjectWalk.addr,
    size,TreeScan.push,fst,snd,pair,Formula.subst,Term.subst_ternary,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,Term.numeral,Term.subst,Fin.cases_zero]
  rfl

def repack {t' r' m' : Term n} (et : Proof Δ (.eq t t')) (er : Proof Δ (.eq r r'))
    (em : Proof Δ (.eq m m')) (ok : Proof Δ (condition N p s log y q tag x t r m f w g)) :
    Proof Δ (condition N p s log y q tag x t' r' m' f w g) := by
  rw [← instantiate] at ok ⊢
  refine Annotation.transport freePattern ?_ ok
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq et (consEq er (consEq em (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (fun i => Fin.elim0 i))))))))))))))

def transfer {f' w' g' : Term n} (ef : Proof Δ (.eq f f')) (ew : Proof Δ (.eq w w'))
    (eg : Proof Δ (.eq g g')) (ok : Proof Δ (condition N p s log y q tag x t r m f w g)) :
    Proof Δ (condition N p s log y q tag x t r m f' w' g') := by
  rw [← instantiate] at ok ⊢
  refine Annotation.transport freePattern ?_ ok
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq ef (consEq ew (consEq eg (fun i => Fin.elim0 i))))))))))))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
