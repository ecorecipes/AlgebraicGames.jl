/-
Axiom audit for the socio-ecological game-theory, cooperative-game, VCG mechanism-design,
and social-choice proof modules of `AlgebraicGamesProofs`.
Every theorem must depend only on `propext`, `Classical.choice`, and `Quot.sound`.
-/
import AlgebraicGamesProofs.CooperativeGames
import AlgebraicGamesProofs.MechanismDesign
import AlgebraicGamesProofs.SocialChoice

-- Cooperative games, Shapley axioms, Core geometry, and Shapley 1971 convex-game theorem
#print axioms AlgebraicGamesProofs.sum_restricted_marginal
#print axioms AlgebraicGamesProofs.sum_marginal_perm
#print axioms AlgebraicGamesProofs.shapley_efficiency
#print axioms AlgebraicGamesProofs.shapley_null_player
#print axioms AlgebraicGamesProofs.shapley_add
#print axioms AlgebraicGamesProofs.shapley_smul
#print axioms AlgebraicGamesProofs.shapley_linear
#print axioms AlgebraicGamesProofs.shapley_symmetry
#print axioms AlgebraicGamesProofs.inCore_individually_rational
#print axioms AlgebraicGamesProofs.inCore_convex
#print axioms AlgebraicGamesProofs.grandCoalition_ge_sum_singletons_of_superadditive
#print axioms AlgebraicGamesProofs.shapley_mem_core_of_convex

-- VCG reverse conservation procurement auctions
#print axioms AlgebraicGamesProofs.vcgSurplus_eq_welfare_diff
#print axioms AlgebraicGamesProofs.vcg_allocatively_efficient
#print axioms AlgebraicGamesProofs.vcg_payment_ge_bid
#print axioms AlgebraicGamesProofs.vcg_payment_zero_of_not_mem
#print axioms AlgebraicGamesProofs.vcg_individually_rational
#print axioms AlgebraicGamesProofs.vcg_truthful_dominant
#print axioms AlgebraicGamesProofs.vcg_info_rent_nonneg

-- PROMETHEE outranking and Condorcet/Schulze social choice
#print axioms AlgebraicGamesProofs.promethee_sum_pos_eq_sum_neg
#print axioms AlgebraicGamesProofs.promethee_netFlow_sum_zero
#print axioms AlgebraicGamesProofs.promethee_netFlow_bounds
#print axioms AlgebraicGamesProofs.condorcet_winner_unique
#print axioms AlgebraicGamesProofs.schulze_beats_irrefl
#print axioms AlgebraicGamesProofs.schulze_beats_asymm
#print axioms AlgebraicGamesProofs.schulze_beats_trans
#print axioms AlgebraicGamesProofs.schulze_relax_monotone
#print axioms AlgebraicGamesProofs.schulze_iter_monotone
#print axioms AlgebraicGamesProofs.schulze_condorcet_consistent
