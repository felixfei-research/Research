import SylvesterOrderBase
import SylvesterBatch05
namespace Sylvester
set_option maxRecDepth 12000
theorem order05 : certified 31056 48537 batch05 := by
  constructor <;> decide +kernel
theorem len05 : batch05.length = 512 := by decide +kernel
end Sylvester
