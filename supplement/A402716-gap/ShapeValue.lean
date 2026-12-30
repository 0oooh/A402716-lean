module
public import GapDefs

/-!
# The balanced extremal shape attains the minimum

Compare to an actual minimizer using the classification and transport
the support count along the resulting isomorphism.
-/

@[expose] public section
namespace CliqueMinimum.Second
open GraphBound GraphBound.OEIS Finset
open scoped Classical

/-- The balanced graph shape alone determines the minimum support size. -/
theorem shape_value {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (hn : 16 ≤ n) (h : Shape G A B n.sqrt ((n-n.sqrt)/n.sqrt)) :
    GraphBound.OEIS.monomials G = cost n n.sqrt := by
  have opt := graph_minimum n (by omega)
  obtain ⟨H, hc, hv⟩ := opt.1
  have he : Extremal H := ⟨hc, fun F hf => hv.le.trans (opt.2 ⟨F, hf, rfl⟩)⟩
  obtain ⟨_, _, hs⟩ := classify (by omega) he
  obtain ⟨f⟩ := shape_iso h hs
  have hg : H.comap f.toEquiv.toEmbedding = G := by
    ext x y
    exact f.map_rel_iff
  have ht := terms_comap H f.toEquiv.toEmbedding univ
  rw [hg, map_univ_equiv] at ht
  exact (monomials_eq G).trans (ht.trans ((monomials_eq H).symm.trans hv))

#print axioms CliqueMinimum.Second.shape_value
end CliqueMinimum.Second
